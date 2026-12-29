"""Generate Lean arithmetic from eight.py scratch files. See eight.md.
No proof by external evaluation. All arithmetic assertions use decide +kernel.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import sys

KEYS = [321120921047069974642880, 321120957075866993606848,
        172366376625569917878304, 172366376625707895808128,
        342703611401927957422112, 515369747617316153073792]
MASK = 2**24 - 1
MODULE = 'FewRows.Eight.Data.'
CHUNKS = MODULE + 'Layer'


def octal(seq):
    return sum(x << (3*i) for i, x in enumerate(seq))


def digits(x, k):
    return [(x >> (3*i)) & 7 for i in range(k)]


def tree(seq):
    if len(seq) == 1:
        return seq[0]
    return f'(.node {tree(seq[::2])} {tree(seq[1::2])})'


def rel(k, r):
    src, dst, perm = r
    rows, target, p = digits(src, k), digits(dst, k), digits(perm, k)
    rm = [None]*8
    for i, j in enumerate(p):
        assert rm[rows[i]] in (None, target[j])
        rm[rows[i]] = target[j]
    free = iter(sorted(set(range(8)) - set(rm)))
    rm = [next(free) if x is None else x for x in rm]
    edges = sum((8*min(x, y)+max(x, y)) << (6*(8*i+j))
                for i, x in enumerate(p) for j, y in enumerate(p) if i < j)
    inv = lambda a: octal(a.index(i) for i in range(len(a)))
    return f'⟨{src},{dst<<56},{edges:#x},{perm},{inv(p)},{octal(rm)},{inv(rm)}⟩'


def signed(x):
    return ('true,' if x < 0 else 'false,') + str(abs(x))


@dataclass
class Group:
    rows: list
    edges: int
    mark: int
    weights: list
    bases: list

    @classmethod
    def read(cls, k, line):
        a = line.split()
        bs = [(int(s), int(b), int(w, 16)) for s, b, w in zip(*[iter(a[k+2:])]*3)]
        g = cls(digits(int(a[0]), k-1), int(a[1]), int(a[2]), list(map(int, a[3:k+2])), bs)
        assert len(bs) == max(g.rows)+2 and sum(g.weights) == -2*sum(b for _, b, _ in bs)
        return g

    def text(self):
        labels = ','.join(f'⟨{r},{signed(w)}⟩' for r, w in zip(self.rows, self.weights))
        edges = ','.join(str(6*i) for i in range(56) if self.edges >> i & 1)
        bases = ','.join(f'⟨{s},{signed(b)},{w:#x}⟩' for s, b, w in self.bases)
        return f'⟨[{labels}],[{edges}],{len(self.bases)-1},{self.mark},[{bases}]⟩'

    def load(self):
        return sum((abs(b) + 8*sum(map(abs, self.weights))) << len(self.rows)
                   for _, b, _ in self.bases)

    def marked(self, t):
        for i, w in enumerate(self.weights):
            if w:
                a, b = i+1, self.mark
                if b and a > b:
                    a, b = b, a
                key = self.edges | octal(self.rows) << 56 | (a+8*b) << 80
                yield 8*t+i, key, max(0, w), max(0, -w)

    def events(self, s):
        for j, (sel, b, w) in enumerate(self.bases):
            if s != sel:
                continue
            mult = 8-j if j+1 == len(self.bases) else 1
            pq = [(max(0, b), max(0, -b))]
            for i, r in enumerate(self.rows):
                if j != r:
                    a = self.weights[i]*mult
                    pq = [z for p, q in pq for z in [(p, q), (p+max(0, a), q+max(0, -a))]]
            for p, q in pq:
                if p != q:
                    yield w & MASK, w >> 24 & MASK, p, q
                else:
                    assert w & ((1<<48)-1) == 0
                w >>= 48
            assert not w


def table(values, depth, width, window, sparse=False):
    """Write only a chunk's increments. Use the shorter of dense and sparse leaves."""
    leaves = [[] for _ in range(1 << depth)]
    mask = (1 << depth)-1
    for i, v in values.items():
        assert i >> depth < 1 << window and 0 <= v < 1 << width
        if v:
            leaves[i & mask].append((i >> depth, v))
    def leaf(xs):
        if not xs:
            return '(.leaf 0)'
        if sparse and len(xs)*(width+window)+128 < width*(1+max(i for i, _ in xs)):
            code = sum((i + (x << window)) << ((width+window)*j) for j, (i, x) in enumerate(xs))
            return f'(.leaf (scatter {window} {width//2} {len(xs)} {code:#x} 0))'
        return f'(.leaf {sum(x << (width*i) for i,x in xs):#x})'
    return tree([leaf(xs) for xs in leaves])


def table_def(name, values, depth, width, window, sparse=False):
    """Bound each definition to 128 leaves. Factor on low bits because
    Table.get and put follow the least significant digit at the root."""
    low = max(0,depth-7)
    if not low:
        return f'def {name} : T :=\n  {table(values,depth,width,window,sparse)}\n'
    buckets = [{} for _ in range(1<<low)]
    for i,x in values.items():
        buckets[i & ((1<<low)-1)][i>>low] = x
    subs = [name+'Part'+str(i) for i in range(len(buckets))]
    body = ''.join(f'def {n} : T :=\n  {table(xs,depth-low,width,window,sparse)}\n'
                   for n,xs in zip(subs,buckets))
    return body+f'def {name} : T :=\n  {tree(subs)}\n'


def blocks(seq, size):
    return [seq[i:i+size] for i in range(0, len(seq), size)]


def pairwise(items, join):
    if len(items) == 1:
        return items[0]
    i = len(items)//2
    return join(pairwise(items[:i], join), pairwise(items[i:], join))


def joined(items, op):
    return pairwise(items, lambda a,b: f'({op} {a} {b})')


def claim(name, expr):
    return f'theorem {name} : {expr} = true := by decide +kernel\n'


class Writer:
    def __init__(self, path, case, measure=False):
        self.dir = path/'FewRows/Eight/Data'/case
        self.measure = measure
        if not measure:
            self.dir.mkdir(parents=True)
        self.case = case
        self.order = []
        self.bytes = defaultdict(int)

    def write(self, name, imports, body, kind):
        header = 'module\n\npublic import '+CHUNKS+'\n'
        for i in dict.fromkeys(imports):
            header += f'public import {MODULE}{self.case}.{i}\n'
        src = header+f'''
@[expose] public section

namespace FewRows
namespace {self.case}

open Chunks

'''+body+f'''
end {self.case}
end FewRows
'''
        p = self.dir/(name+'.lean')
        if not self.measure:
            p.write_text(src)
        self.bytes[kind] += len(src.encode())
        self.order.append(name)

    def done(self):
        if not self.measure:
            (self.dir/'order.txt').write_text(''.join(n+'\n' for n in self.order))
        print(self.case, len(self.order), 'modules', dict(self.bytes), 'total', sum(self.bytes.values()))


def read_meta(path, k):
    with (path/f'{k}.meta').open() as f:
        meta = tuple(map(int, next(f).split()))
        parts = [tuple(map(int, line.split())) for line in f]
    return meta, parts


def get_groups(path, k):
    with (path/f'{k}.groups').open() as f:
        for line in f:
            yield Group.read(k, line)


def load_keys(path, k, selectors):
    keys = {s:{} for s in selectors}
    with (path/f'{k}.keys').open() as f:
        for line in f:
            if int(line.partition(' ')[0]) in keys:
                s, i, key, p, q = map(int, line.split())
                assert i not in keys[s] and p >= q
                keys[s][i] = (key, p, q)
    return keys


def emit_rel(writer, k, rels):
    # Low bits route between subtrees. Each subtree can be validated independently.
    depth = (len(rels)-1).bit_length()
    count = 1 << max(0, depth-6)
    parts = []
    for i in range(count):
        name = f'R{k}b{i}'
        entries = [f'(.leaf {rel(k,r)})' for r in rels[i::count]]
        entries.extend([entries[0]]*((1<<depth)//count-len(entries)))
        parts.append((name, f'def {name} : Table Relabel :=\n  {tree(entries)}\n\n'))
    imports = []
    sub = max(1,count//8)
    for i in range(sub):
        part = parts[i::sub]
        name = f'Rel{k}p{i}'
        body = ''.join(t for _, t in part)
        body += f'def {name} : Table Relabel :=\n  {tree([n for n,_ in part])}\n\n'
        body += claim(name+'Ok', f'{name}.all (Relabel.valid 8 {k})')
        writer.write(name, [], body, 'relabels')
        imports.append(name)
    name = f'relabels{k}'
    body = f'def {name} : Table Relabel :=\n  {tree(imports)}\n\n'
    proof = 'by\n  simp only ['+', '.join([name, 'Table.all', 'Bool.and_self']+[x+'Ok' for x in imports])+']'
    if len(imports)==1:
        proof=imports[0]+'Ok'
    body += f'theorem {name}Ok : {name}.all (Relabel.valid 8 {k}) = true := {proof}\n'
    writer.write('Rel'+str(k), imports, body, 'relabels')


def emit_groups(writer, k, prefix, gs, selectors, special, group_size):
    names = []
    for a,b in [(0,special),(special,len(gs))]:
        for first in range(a,b,group_size):
            group = gs[first:min(first+group_size,b)]
            name = prefix+str(len(names))
            body = f'def {name} : List Group :=\n  ['+',\n   '.join(g.text() for g in group)+']\n\n'
            body += claim(name+'Valid', f'{name}.all (Group.valid 8 {k-1} {selectors})')
            if first >= special:
                body += claim(name+'Pos', f'{name}.all Group.nonneg')
            elif k == 8:
                body += claim(name+'Plain', f'{name}.all (fun g => Nat.beq g.mark 0)')
            writer.write(name, [], body, 'groups')
            names.append((name, first, group))
    return names


def masked_rel(writer,k,rels,used):
    """Retain the real lookup depth and addresses, fill unused branches
    with one valid entry. No selected witness is changed."""
    depth = (len(rels)-1).bit_length()
    body = f'def filler : Table Relabel := .leaf {rel(k,rels[0])}\n'
    def make(ids,d):
        if not ids:
            return 'filler'
        if d==depth:
            i, = ids
            return f'(.leaf {rel(k,rels[i])})'
        lo = make([i for i in ids if not i>>d&1],d+1)
        hi = make([i for i in ids if i>>d&1],d+1)
        return f'(.node {lo} {hi})'
    body += f'def relabels{k} : Table Relabel := {make(list(used),0)}\n'
    body += claim(f'relabels{k}Ok',f'relabels{k}.all (Relabel.valid 8 {k})')
    writer.write('Rel'+str(k),[],body,'relabels')


def pilot(args):
    """Self-contained tests, reindex positions and relabels for the selected support."""
    path, k, s = args.input, args.size, args.selector
    writer = Writer(args.root, args.name)
    (D, B, S, special, _, load), parts = read_meta(path, k)
    W = args.window
    keys = load_keys(path,k,[s])[s]
    strict = {i:x for i,(x,_,_) in keys.items() if x in KEYS}
    if args.start or args.full_width:
        assert args.limit
    if args.focus:
        assert strict
    if args.limit:
        assert not args.focus
    gs, total, visited, new_special = [], 0, 0, 0
    for i,g in enumerate(get_groups(path,k)):
        if i<args.start or not any(j==s for j,_,_ in g.bases):
            continue
        ev = list(g.events(s))
        if args.focus and not any(x in strict for x,_,_,_ in ev):
            continue
        if args.limit and total+len(ev)>args.limit:
            break
        gs.append(g)
        new_special += i<special
        total += len(ev)
        visited += sum(1<<sum(r!=j for r in g.rows) for j,(t,_,_) in enumerate(g.bases) if t==s)
    assert gs
    indices, ren, delta = {}, {}, defaultdict(int)
    for g in gs:
        for i,r,p,q in g.events(s):
            indices.setdefault(i,i if args.full_width else len(indices))
            ren.setdefault(r,len(ren))
            delta[indices[i]] += p+(q<<B)
    for g in ([] if args.full_width else gs):
        for j,(sel,b,w) in enumerate(g.bases):
            z, off = 0, 0
            if sel == s:
                for _ in range(1<<sum(r!=j for r in g.rows)):
                    i,r = w & MASK,w >> 24 & MASK
                    if i in indices and r in ren:
                        z |= (indices[i]+(ren[r]<<24))<<off
                    off += 48
                    w >>= 48
            g.bases[j] = sel,b,z
    rels = [tuple(map(int,line.split())) for line in (path/f'{k}.rel').read_text().splitlines()]
    names = emit_groups(writer,k,'G',gs,S,new_special,40)
    imports = [n for n,_,_ in names]+['Rel'+str(k)]
    fmt = f'def fmt : Format := ⟨8,{k},{B},{W}⟩\n\n'
    if args.full_width:
        print('global positions',min(indices),max(indices),'maximum relabel',max(ren))
        masked_rel(writer,k,rels,ren)
        depth = max(0,(parts[s][3]-1).bit_length()-W)
        tkeys = {i:x for i,(x,_,_) in keys.items()}
        writer.write('Keys',[],table_def('keys',tkeys,depth,96,W),'keys')
        imports.append('Keys')
    else:
        emit_rel(writer,k,[rels[i] for i in ren])
        tkeys = {x:keys[i][0] for i,x in indices.items()}
        depth = max(0,(len(tkeys)-1).bit_length()-W)
        fmt += f'def keys : T :=\n  {table(tkeys,depth,96,W)}\n\n'
    fmt += table_def('delta',delta,depth,2*B,W,True)+'\n'
    fmt += f'def groups : List Group := {joined([n for n,_,_ in names],"List.append")}\n\n'
    fmt += claim('checkRun',f'delta.isResult (fmt.run relabels{k} keys {s} groups (blank keys))')
    fmt += f'theorem ran : fmt.run relabels{k} keys {s} groups (blank keys) = some delta := result checkRun\n'
    if args.focus or (k==8 and not args.limit and s>1):
        for i,x in strict.items():
            a = delta[indices[i]]
            assert (a % (1<<B))-(a>>B) == keys[i][1]-keys[i][2] > 0
            fmt += claim('positive'+str(KEYS.index(x)+1),f'fmt.positiveAt keys delta {indices[i]} {x}')
    if not args.focus and not args.limit:
        assert k==8 and s>1 and len(delta)==len(keys)
        assert all(delta[j]==keys[i][1]+(keys[i][2]<<B) for i,j in indices.items())
        fmt += claim('allSigns','fmt.nonneg delta')
        fmt += f"""def piece : CheckedPiece 8 7 {s} [] groups :=
  checked (fmt := fmt) (K := 7) (keys := keys) (start := blank keys)
    ⟨rfl, rfl, by decide, by decide, relabels8Ok⟩ rfl ran (a := 0) rfl
    (b := {sum(g.load() for g in gs)}) (by decide +kernel) (by decide +kernel) allSigns

#print axioms piece
"""
    fmt += f'#print axioms ran\n#print axioms relabels{k}Ok\n'
    if 'theorem allSigns' in fmt:
        fmt += '#print axioms allSigns\n'
    for i in range(1,7):
        if f'theorem positive{i}' in fmt:
            fmt += f'#print axioms positive{i}\n'
    writer.write('Run',imports,fmt,'run')
    print(k,s,'groups',len(gs),'lists',visited,'puts',total,'keys',len(indices),'relabels',len(ren))
    writer.done()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('root',type=Path)
    parser.add_argument('name')
    parser.add_argument('size',type=int,choices=[6,7,8])
    parser.add_argument('selector',type=int,nargs='?',default=0)
    parser.add_argument('--window',type=int,default=8)
    parser.add_argument('--limit',type=int)
    parser.add_argument('--focus',action='store_true')
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--full-width',action='store_true')
    a = parser.parse_args()
    assert a.name.isascii() and a.name.isalnum() and a.name[0].isalpha()
    pilot(a)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('run with assertions enabled')
    main()
