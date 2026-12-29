"""Generate composable selector proofs from the packed files, sharing inputs."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from eight_lean import (KEYS, Writer, claim, emit_rel, get_groups, joined,
                        load_keys, octal, pairwise, read_meta, table_def)


@dataclass
class Block:
    name: str
    first: int
    groups: list
    work: dict


def count_work(g):
    work = defaultdict(int)
    for j,(s,_,_) in enumerate(g.bases):
        work[s] += 1 << sum(r!=j for r in g.rows)
    return work


# Also emit the one-row witness on the actual first block of the
# nonnegative tail. This is Group.isRow unfolded through Group.label.
ROW = """
def row : Group := ordinary7b0.headD ⟨[], [], 0, 0, []⟩

theorem rowHead : row ∈ ordinary7b0 := by
  unfold row ordinary7b0
  exact List.mem_cons_self

theorem rowTest : (row.edges.isEmpty && (Nat.beq row.mark 0 &&
    (Nat.beq (Format.rowsOf row.labels) 0 && (row.nonneg &&
      Nat.blt 0 (row.labels.getD 0 ⟨0, false, 0⟩).weight)))) = true := by
  decide +kernel

#print axioms rowHead
#print axioms rowTest
"""


def inputs(path, writer, k, budget, only_special, row_only=False):
    # Fixed binary association for a list everywhere, at both its occurrences
    # (expansion and projection). Cut at subtrees, never re-associate.
    (_,_,S,special,_,_),_ = read_meta(path,k)
    it = get_groups(path,k)
    gs = list(islice(it,special) if only_special else it)
    sides = []
    for a,b,tag in [(0,special,'special'),(special,len(gs),'ordinary')]:
        if row_only and tag=='special':
            continue
        if only_special and tag=='ordinary':
            break
        tag += str(k-1)
        seq = []
        first = a
        while first < b:
            work = defaultdict(int)
            last = first
            while last < min(b,first+40):
                w = count_work(gs[last])
                if last>first and any(work[s]+v>budget for s,v in w.items()):
                    break
                for s,v in w.items():
                    work[s] += v
                last += 1
            g = gs[first:last]
            name = tag+'b'+str(len(seq))
            body = f'def {name} : List Group :=\n  ['+',\n   '.join(x.text() for x in g)+']\n\n'
            body += claim(name+'Ok',f'{name}.all (Group.valid 8 {k-1} {S})')
            if a==special:
                body += claim(name+'Pos',f'{name}.all Group.nonneg')
            body += f'theorem {name}Load : loads 8 {name} = {sum(x.load() for x in g)} := by decide +kernel\n'
            if name=='ordinary7b0':
                body += ROW
            writer.write(name,[],body,'groups')
            if row_only:
                return
            seq.append(Block(name,first,g,dict(work)))
            first = last
        sides.append(seq)
        if seq:
            names = [x.name for x in seq]
            body = f'def {tag} : List Group := {joined(names,"List.append")}\n'
            body += (f'theorem {tag}Ok : {tag}.all (Group.valid 8 {k-1} {S}) = true :=\n  '
                     +joined([n+'Ok' for n in names],'validJoin')+'\n')
            if a==special:
                body += (f'theorem {tag}Pos : {tag}.all Group.nonneg = true :=\n  '
                         +joined([n+'Pos' for n in names],'validJoin')+'\n')
            body += (f'theorem {tag}Load : loads 8 {tag} = {sum(x.load() for x in gs[a:b])} :=\n  '
                     +joined([n+'Load' for n in names],'groupLoad')+'\n')
            if tag=='ordinary7':
                size = len(seq)
                body += 'theorem rowMem : row ∈ ordinary7 := by\n  unfold ordinary7\n'
                while size>1:
                    body += '  apply List.mem_append_left\n'
                    size //= 2
                body += '  exact rowHead\n#print axioms rowMem\n'
            writer.write(tag,names,body,'groups')
        else:
            assert k==6 and a==b==0
    return [side for side in sides if side]


def splitting(seq, allowed, leaf, ops):
    if len(seq)==1 or allowed(seq):
        return leaf(seq)
    i = len(seq)//2
    return merge(splitting(seq[:i],allowed,leaf,ops),
                 splitting(seq[i:],allowed,leaf,ops),ops)


def merge(x, y, ops):
    # Order of the plus in Chunks.run_append is reversed.
    return tuple(f'(plus {b} {a})' if op=='plus' else
                 f'({op} {a} {b} (by decide +kernel))' if op.startswith('charge') else
                 f'({op} {a} {b})' for a,b,op in zip(x,y,ops,strict=True))


class Selector:
    def __init__(self,args,w,k,s,groups,projection):
        self.k,self.s,self.w = k,s,w
        self.groups,self.projection = groups,projection
        self.name = f'L{k}S{s}'
        self.window = args.window
        self.budget = args.work
        (self.D,self.bits,_,_,_,self.load),parts = read_meta(args.input,k)
        _,_,n,length,self.events = parts[s]
        self.keys = load_keys(args.input,k,[s])[s]
        assert n==len(self.keys) and self.load.bit_length()==self.bits
        self.depth = max(0,(length-1).bit_length()-self.window)
        self.total = defaultdict(int)
        self.visits = self.puts = self.pieces = self.charges = 0
        self.imports = []
        self.table_name = self.name+'Tables'
        body = f'def fmt : Format := ⟨8,{k},{self.bits},{self.window}⟩\n\n'
        body += table_def('keys',{i:x for i,(x,_,_) in self.keys.items()},self.depth,96,self.window)
        self.write('Tables',[],body,'keys')

    def write(self,name,imports,body,kind):
        self.w.write(self.name+name,imports,f'namespace {self.name}\n\n'+body+
                     f'\nend {self.name}\n',kind)

    def add(self,vals,i,p,q):
        v = p+(q<<self.bits)
        vals[i] += v
        self.total[i] += v

    def delta(self,name,vals):
        packed = table_def(name,vals,self.depth,2*self.bits,self.window,True)
        return packed.replace(':=\n  ',':= ',1) if self.depth<=7 else packed

    def charge(self,blocks):
        n = f'Charge{self.charges}'
        self.charges += 1
        self.imports.append(self.name+n)
        i = blocks[0].first
        vals = defaultdict(int)
        load = 0
        for b in blocks:
            for t,g in enumerate(b.groups,b.first):
                for x,key,p,q in g.marked(t):
                    assert self.keys[x][0]==key
                    self.add(vals,x,p,q)
                    load += p+q
        names = [b.name for b in blocks]
        body = f'def {n} : List Group := {joined(names,"List.append")}\n'
        body += self.delta(n+'D',vals)
        step = f'fmt.addKeys keys 0 (markedAll {n} {i}) (blank keys)'
        body += claim(n+'Check',f'{n}D.isResult ({step})')
        body += f'theorem {n}Ok : {step} = some {n}D := result {n}Check\n'
        body += f'theorem {n}Load : extraLoad (markedAll {n} {i}) = {load} := by decide +kernel\n'
        self.write(n,[self.table_name]+names,body,'projections')
        return n+'D',n+'Ok',n+'Load'

    def seed(self):
        if self.k<8:
            tag = f'special{self.k}'
            self.imports.append(tag)
            assert self.s==0
            return f'(markedAll {tag} 0)',*splitting(
                self.projection,lambda seq: sum(len(b.groups) for b in seq)<=240,
                self.charge,['plus','chargeJoin','chargeLoad'])
        vals = defaultdict(int)
        for t,i,key,p,q in [(0,0,octal(range(8))<<56,self.D,0),(1,0,0,0,self.D//128)]:
            if t==self.s:
                assert self.keys[i][0]==key
                self.add(vals,i,p,q)
        n = 'Start'
        body = self.delta('seedD',vals)
        step = f'fmt.addKeys keys {self.s} initial (blank keys)'
        body += claim('seedCheck',f'seedD.isResult ({step})')
        body += f'theorem seedOk : {step} = some seedD := result seedCheck\n'
        self.write(n,[self.table_name,'Initial'],body,'projections')
        self.imports.append(self.name+n)
        return 'initial','seedD','seedOk','initialLoad'

    def piece(self,blocks):
        k,s = self.k,self.s
        vals = defaultdict(int)
        for b in blocks:
            self.visits += b.work.get(s,0)
            for g in b.groups:
                for i,_,p,q in g.events(s):
                    self.add(vals,i,p,q)
                    self.puts += 1
        n = f'Piece{self.pieces}'
        self.pieces += 1
        names = [b.name for b in blocks]
        body = f'def {n} : List Group := {joined(names,"List.append")}\n'
        step = f'fmt.run relabels{k} keys {s} {n} (blank keys)'
        if any(s in b.work for b in blocks):
            body += self.delta(n+'D',vals)
            body += claim(n+'Check',f'{n}D.isResult ({step})')
            proof = 'result '+n+'Check'
        else:
            body += f'def {n}D := blank keys\n'
            body += claim(n+'Check',f'absent {s} {n}')
            proof = f'skip _ _ _ {n}Check _'
        body += f'theorem {n}Ok : {step} = some {n}D := {proof}\n'
        self.write(n,[self.table_name,'Rel'+str(k)]+names,body,'pieces')
        self.imports.append(self.name+n)
        return n+'D',n+'Ok'

    def output(self):
        k,s = self.k,self.s
        e,start,init,iload = self.seed()
        ops = ['plus','run_append']
        def ok(bs):
            return len(bs)<=12 and sum(b.work.get(s,0) for b in bs)<=self.budget
        sides = [splitting(side,ok,self.piece,ops) for side in self.groups]
        delta,run = pairwise(sides,lambda x,y:merge(x,y,ops))
        tags = [f'ordinary{k-1}'] if k==6 else [f'special{k-1}',f'ordinary{k-1}']
        self.imports.extend(tags)
        l = joined(tags,'List.append')
        weight = joined([t+'Load' for t in tags],'groupLoad')
        assert self.puts==self.events and len(self.keys)==len(self.total)
        assert all(self.total[i]==p+(q<<self.bits) for i,(_,p,q) in self.keys.items())
        body = f'def startTable : T := {start}\n'
        body += f'theorem startOk : fmt.addKeys keys {s} {e} (blank keys) = some startTable :=\n  {init}\n'
        body += f'def runDelta : T := {delta}\n'
        body += f'theorem runOk : fmt.run relabels{k} keys {s} {l} (blank keys) = some runDelta :=\n  {run}\n'
        body += f'def finalTable : T := plus runDelta startTable\n'
        body += f'theorem done : fmt.run relabels{k} keys {s} {l} startTable = some finalTable := combine startOk runOk\n'
        body += f'theorem bound : extraLoad {e} = {self.load-sum(g.load() for side in self.groups for b in side for g in b.groups)} :=\n  {iload}\n'
        self.write('Sum',self.imports,body,'finish')
        self.finish(l,e,weight)
        print(self.name,'lists',self.visits,'puts',self.puts,'keys',len(self.keys),
              'pieces',self.pieces,'charges',self.charges,flush=True)

    def finish(self,l,e,weight):
        k,s = self.k,self.s
        total = self.puts+len(self.keys)
        d = min(self.depth,max(0,((total-1)//75000).bit_length()))
        imports = [self.name+'Sum']
        def signs(prefix,t):
            if len(prefix)<d:
                a = signs(prefix+'L',f'(left {t})')
                b = signs(prefix+'R',f'(right {t})')
                return f'(signJoin (t := {t}) {a} {b})'
            n = 'Sign'+prefix
            self.write(n,[self.name+'Sum'],claim(n,'fmt.nonneg '+t),'signs')
            imports.append(self.name+n)
            return n
        proof = signs('','finalTable')
        body = f'theorem allSigns : fmt.nonneg finalTable = true := {proof}\n'
        body += f"""def piece : CheckedPiece 8 {k-1} {s} {e} {l} :=
  checked ⟨rfl, rfl, by decide, by decide, relabels{k}Ok⟩ startOk done
    bound {weight} (by decide +kernel) allSigns

#print axioms startOk
#print axioms done
#print axioms allSigns
#print axioms piece
"""
        for i,(x,p,q) in self.keys.items():
            if x in KEYS:
                name = 'positive'+str(KEYS.index(x)+1)
                body += claim(name,f'fmt.positiveAt keys finalTable {i} {x}')
                body += f'theorem {name}At : piece.PositiveAt {i} {x} := {name}\n'
                body += f'#print axioms {name}At\n'
        self.write('Finish',imports,body,'finish')


def assemble(writer, D, count, covers):
    # Emit only when all selectors have been requested. The type checker
    # will require exactly the lists used at both adjacent levels.
    assert sorted(covers)==sorted(KEYS)
    imports = ['L6S0Finish','L7S0Finish']+[f'L8S{s}Finish' for s in range(count)]
    body = f"""def topPiece : (s : Nat) → s < {count} →
    CheckedPiece 8 7 s initial (special7 ++ ordinary7)
"""
    for s in range(count):
        body += f'  | {s}, _ => L8S{s}.piece\n'
    body += f"""  | _j + {count}, h => False.elim ((Nat.not_lt_of_le (Nat.le_add_left _ _)) h)

def layers : ThreeLayers where
  D := {D}
  g := {D//128}
  free := {octal(range(8))<<56}
  sFree := 0
  iFree := 0
  sOne := 1
  iOne := 0
  S5 := 1
  S6 := 1
  S7 := {count}
  five := ordinary5
  six := special6
  sixOrd := ordinary6
  seven := special7
  ordinary := ordinary7
  freeKey := ⟨by decide +kernel, by decide, by decide⟩
  pos := by decide
  ratio := by decide +kernel
  pos5 := by decide
  pos6 := by decide
  free_lt := by decide
  one_lt := by decide
  valid5 := ordinary5Ok
  valid6 := special6Ok
  valid6Ord := ordinary6Ok
  nonneg6Ord := ordinary6Pos
  valid7 := special7Ok
  validOrd := ordinary7Ok
  nonneg5 := ordinary5Pos
  nonnegOrd := ordinary7Pos
  first := by
    intro s h
    have e : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst s
    exact L6S0.piece
  second := by
    intro s h
    have e : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst s
    exact L7S0.piece
  top := topPiece

#print axioms layers

"""
    for j,key in enumerate(KEYS,1):
        s,i = covers[key]
        body += f"""theorem cover{j} : ∃ s, ∃ h : s < layers.S7, ∃ i,
    (layers.top s h).PositiveAt i {key} :=
  ⟨{s}, by decide +kernel, {i}, L8S{s}.positive{j}At⟩
#print axioms cover{j}

"""
    writer.write('Instance',imports,body,'finish')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('root',type=Path)
    parser.add_argument('name')
    parser.add_argument('targets',nargs='+',help='6, 7, 8.SELECTOR, row or all')
    parser.add_argument('--window',type=int,default=8)
    parser.add_argument('--work',type=int,default=4500)
    parser.add_argument('--measure',action='store_true',help='count bytes and verify lanes without writing Lean')
    a = parser.parse_args()
    assert a.name.isascii() and a.name.isalnum() and a.name[0].isalpha()
    if a.targets==['row']:
        w = Writer(a.root,a.name,a.measure)
        inputs(a.input,w,8,a.work,False,True)
        w.done()
        return
    want = defaultdict(set)
    count = read_meta(a.input,8)[0][2]
    all_targets = ['6','7']+[f'8.{s}' for s in range(count)]
    for target in (all_targets if a.targets==['all'] else a.targets):
        k,_,s = target.partition('.')
        assert k in ('6','7','8')
        want[int(k)].add(int(s or '0'))
    w = Writer(a.root,a.name,a.measure)
    covers = {}
    groups = {}
    for k in (6,7,8):
        if k in want or k-1 in want:
            groups[k] = inputs(a.input,w,k,a.work,k not in want)
    for k in sorted(want):
        meta,parts = read_meta(a.input,k)
        if k==8:
            d = meta[0]
            text = f'def initial : List Extra := [⟨0,0,{octal(range(8))<<56},{d},0⟩,⟨1,0,0,0,{d//128}⟩]\n'
            text += f'theorem initialLoad : extraLoad initial = {d+d//128} := by decide +kernel\n'
            w.write('Initial',[],text,'keys')
        rels = [tuple(map(int,t.split())) for t in (a.input/f'{k}.rel').read_text().splitlines()]
        emit_rel(w,k,rels)
        for s in sorted(want[k]):
            assert 0<=s<len(parts)
            sel = Selector(a,w,k,s,groups[k],groups[k+1][0] if k<8 else None)
            sel.output()
            if k==8:
                for i,(x,p,q) in sel.keys.items():
                    if x in KEYS:
                        assert x not in covers and p>q
                        covers[x] = (s,i)
            del sel
    if sum(map(len,want.values()))==count+2:
        assemble(w,read_meta(a.input,8)[0][0],count,covers)
    w.done()


if __name__ == '__main__':
    if not __debug__:
        sys.exit('run with assertions enabled')
    main()
