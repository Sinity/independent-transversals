"""Use with the pinned eight_layers.py. Only active expansion modules change."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import eight_layers as layers
import eight_lean as el


class ReplayWriter(el.Writer):
    def write(self, name, imports, body, kind):
        if kind != 'pieces' or '.isResult (fmt.run ' not in body:
            return super().write(name, imports, body, kind)
        assert body.count('.isResult (fmt.run ') == body.count(':= result ') == 1
        body = body.replace('.isResult (fmt.run ', '.isResult (Fast.run fmt ')
        body = body.replace(':= result ', ':= Fast.result ')
        # Upstream emits a single common import. Both variants re-export Layer.
        saved = el.CHUNKS
        try:
            el.CHUNKS = el.MODULE + ('Packed' if 'Fast.block ' in body else 'Fast')
            super().write(name, imports, body, kind)
        finally:
            el.CHUNKS = saved


class PackedSelector(layers.Selector):
    def delta(self, name, vals):
        if not name.startswith('Piece') or self.depth < 3:
            return super().delta(name, vals)
        W, B = self.window, self.bits
        buckets = [[] for _ in range(1 << self.depth)]
        for idx, x in vals.items():
            pos, leaf = divmod(idx, len(buckets))
            assert 0 <= x < (1 << (2*B)) and pos < 1 << W
            if x:
                buckets[leaf].append((pos, x % (1 << B), x >> B))

        # Keep payloads small. Split on the low bit, as Table.get does.
        def tree(xs):
            d = len(xs).bit_length()-1
            if d > 4 or (d and sum(map(len, xs)) > 64):
                return f'(.node {tree(xs[::2])} {tree(xs[1::2])})'
            index = offset = payload = 0
            u = max((p.bit_length() for ys in xs for _,p,_ in ys), default=0)
            v = max((q.bit_length() for ys in xs for _,_,q in ys), default=0)
            # Within a block we visit leaves from left to right.
            for j in range(len(xs)):
                ys = xs[int(f'{j:0{d}b}'[::-1], 2)]
                assert max(len(ys), offset) < 65536
                index |= (len(ys) + (offset << 16)) << (32*j)
                for i,p,q in ys:
                    payload |= (i + (p << W) + (q << (W+u))) << (offset * (W+u+v))
                    offset += 1
            return f'(Fast.block {W} {B} {u} {v} {index:#x} {payload:#x} {d} 0)'
        return f'def {name} : T := {tree(buckets)}\n'



if __name__ == '__main__':
    if not __debug__:
        sys.exit('run with assertions enabled')
    layers.Writer = ReplayWriter
    if '--pack' in sys.argv:
        sys.argv.remove('--pack')
        layers.Selector = PackedSelector
    layers.main()
