"""Writes Marks/Identity/Data.lean: the 19 terms of identity.txt and the 75 types of hosts.

Run from lean-three-marked-rows. With --check, compares with the file instead of writing it.
Nothing here is trusted by Lean: tables, relations and the identity are checked there.
"""
import sys
from collections import Counter
from fractions import Fraction as Q
from math import factorial, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ORDER = "C4 C3 C2 P4 L4 P3 L3 P2 L2 P1 U".split()


def block(b):
    """Rows, positions (row, partner, marked), symmetry divisor."""
    if b == "U":
        return 1, [(0, None, 0)], 1
    j, k, s = int(b[1:]), b[0], []
    if k == "P":
        s.append((0, None, 1))
    for i in range(j if k == "C" else j - 1):
        s.append((i, None, 0))
        s.append(((i + 1) % j, len(s) - 1, 0))
    return j, s, {"C": 2 * j, "P": 1, "L": 2}[k]


def terms():
    out = []
    for line in (ROOT.parent / "computations/three-marked-rows/identity.txt").read_text().splitlines():
        c, *bs = line.split()
        bs.sort(key=ORDER.index)
        rows, links, marks, r, div = [], [], [], 0, 1
        for b in bs:
            j, s, d = block(b)
            o = len(rows)
            for i, (a, p, m) in enumerate(s):
                rows.append(r + a)
                if p is not None:
                    links.append((o + p, o + i))
                if m:
                    marks.append(o + i)
            r += j
            div *= d
        div *= prod(factorial(m) for m in Counter(bs).values())
        out.append((Q(c) / div, bs, rows, links, marks))
    return out


def types(n, lo=1):
    if not n:
        yield ()
    for i in range(lo, n + 1):
        for tail in types(n - i, i):
            yield (i,) + tail
            if i >= 2 and (not tail or tail[0] != i):
                yield (-i,) + tail


def canonical(h):
    """Rings before paths, then by length."""
    return tuple(sorted(h, key=lambda s: (s > 0, abs(s))))


def mates(h):
    m, o = [16] * 16, 0
    for s in h:
        k = abs(s)
        for j in range(k if s < 0 else k - 1):
            a, b = 2 * (o + j) + 1, 2 * (o + (j + 1) % k)
            m[a], m[b] = b, a
        o += k
    return m


def lean():
    T = terms()
    D = lcm(*(t[0].denominator for t in T))
    L = ["import Marks.Identity.Search", "", "/-! Written by `tests/identity_data.py`. The 19 terms and the 75 types. -/", "",
         "namespace Marks.Identity", "",
         "/-- A term. `w / den` is its coefficient if ordered placements are counted. `later` lists the relations",
         "of position `i` to the later ones. -/",
         "structure Tm where", "  w : ℕ", "  rows : List ℕ", "  links : List (ℕ × ℕ)", "  marks : List ℕ",
         "  later : List (List ℕ)", "",
         "/-- The common denominator. -/", f"def den : ℕ := {D}", "", "def terms : List Tm := ["]
    rowsout = []
    for q, bs, rows, links, marks in T:
        k = len(rows)
        tri = [[0 if rows[i] == rows[j] else 2 if (i, j) in links else 1 for j in range(i + 1, k)] for i in range(k)]
        rowsout.append(f"  -- {' '.join(bs)}\n  ⟨{q * D}, {rows}, {links}, {marks},\n    {tri}⟩")
    L.append(",\n".join(rowsout) + "]")
    L += ["", "/-- A type of hosts: mates, masks, and the mask of the free ports. -/",
          "structure Host where", "  mate : List ℕ", "  tab : List Entry", "  free : ℕ", ""]
    hs = sorted({canonical(h) for h in types(8)})
    assert len(hs) == 75
    names = []
    for c in range(5):
        L.append(f"def hosts{c} : List Host := [")
        out = []
        for h in hs[c::5]:
            m = mates(h)
            tab = []
            for p in range(16):
                r, e = 3 << (p // 2 * 2), 0 if m[p] == 16 else 1 << m[p]
                tab.append((p, r, 65535 ^ (r | e), e))
            free = sum(1 << p for p in range(16) if m[p] == 16)
            out.append(f"  -- {h}\n  ⟨{m},\n    {str(tab[:4])[:-1]},\n    {str(tab[4:8])[1:-1]},\n    {str(tab[8:12])[1:-1]},\n    {str(tab[12:])[1:]},\n    {free}⟩")
        L.append(",\n".join(out) + "]")
        L.append("")
    L += ["def hosts : List Host := hosts0 ++ hosts1 ++ hosts2 ++ hosts3 ++ hosts4", "", "end Marks.Identity", ""]
    return "\n".join(L)


if __name__ == "__main__":
    f = Path(__file__).resolve().parents[1] / "Marks/Identity/Data.lean"
    if "--check" in sys.argv:
        assert f.read_text() == lean()
        print("Data.lean agrees with identity.txt: 19 terms, 75 types")
    else:
        f.write_text(lean())
