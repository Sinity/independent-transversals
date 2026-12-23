"""Draws the figures of local-lemma.tex and checks the examples in exact arithmetic.
Run: python3 -I figures.py"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import math, random

here = Path(__file__).resolve().parent

# The round table: n people look left or right, two neighbours looking at each other conflict.
def ring_count(n):
    return sum(all(not (c[i] == 1 and c[(i + 1) % n] == 0) for i in range(n)) for c in product((0, 1), repeat=n))
assert all(ring_count(n) == 2 for n in range(3, 13))          # probability 2 / 2^n

# Section 2: the thresholds t_0 = 1, t_h = 1 - r / t_(h-1) reach 0 exactly when r > 1/4.
def heights(r, limit=10**4):
    t, h = 1.0, 0
    while t > r and h < limit: t, h = 1 - r / t, h + 1
    return h + 1 if h < limit else None
def tree_check(r, s, k):
    """Exact loads in the tree: each vertex has k children, the average load of every variable is at most s."""
    t = [F(1)]
    while t[-1] > r: t.append(1 - r / t[-1])
    t.append(F(0)); H = len(t) - 1
    for h in range(H + 1):
        down = (1 - t[h]) * t[h - 1] if h else F(0)
        up = (1 - t[h + 1]) / k * t[h] if h < H else F(0)
        assert down + up <= s
    return H
print("tree heights:", {s: tree_check(F(s) - F(1, 200), F(s), 100) for s in ("27/100", "3/10", "1/3")})
assert heights(0.25) is None

# Section 4: 2m rows of 2m - 1 labels, classes 1, ..., 2m - 1 with m dark and m light labels.
def rows(m):
    R = [[(i, 1)] * m + [(i + 1, 0)] * (m - 1) for i in range(1, m)]
    R.append([(1, 0)] * m + [(i, 0) for i in range(2, m + 1)])
    flip = [[(2 * m - c, 1 - side) for c, side in row] for row in R]
    return R + flip
def has_transversal(R):
    """Rows as sets of (class, side); search for a choice that never uses both sides of a class."""
    def go(i, used):
        return i == len(R) or any((c, 1 - s) not in used and go(i + 1, used | {(c, s)}) for c, s in sorted(set(R[i])))
    return go(0, frozenset())
for m in range(1, 8):
    R = rows(m); every = [x for r in R for x in r]
    assert len(R) == 2 * m and all(len(r) == 2 * m - 1 for r in R)
    assert all(every.count((c, s)) == m for c in range(1, 2 * m) for s in (0, 1))
    assert all(len({c for c, _ in r}) == len(set(r)) for r in R)     # no conflict inside a row
    assert not has_transversal(R)
    for i in range(2 * m):                                           # without any one row a choice exists
        assert has_transversal(R[:i] + R[i + 1:])
print("rows of 2m - 1 labels without a conflict-free choice: m = 1, ..., 7")

def write(name, lines): (here / name).write_text("\n".join(lines) + "\n")

# Figure 1: round table
o = [r"\begin{tikzpicture}[x=1mm,y=1mm]", r"\fill[paper] (0,0) circle (10.5);"]
choice = [1, 1, 0, 1, 0, 0, 1, 1]                                    # 1: clockwise
n = len(choice)
bad = {i for i in range(n) if choice[i] == 1 and choice[(i + 1) % n] == 0}
bad |= {(i + 1) % n for i in bad}
for i, c in enumerate(choice):
    a = 90 - 360 * i / n
    col = "clay" if i in bad else "jade"
    x, y = 15.5 * math.cos(math.radians(a)), 15.5 * math.sin(math.radians(a))
    b = a - 90 if c else a + 90
    o.append(rf"\fill[{col}] ({x:.2f},{y:.2f}) circle (2.1);")
    dx, dy = math.cos(math.radians(b)), math.sin(math.radians(b))
    o.append(rf"\draw[-{{Stealth[length=4.6pt]}},{col},line width=.9pt] ({x + 2.3 * dx:.2f},{y + 2.3 * dy:.2f})--({x + 5.4 * dx:.2f},{y + 5.4 * dy:.2f});")
write("fig-table.tex", o + [r"\end{tikzpicture}"])

# Figure 2: the two scales
W = 118                                                              # mm for loads 0 to 0.62
X = lambda s: W * s / 0.62
o = [r"\begin{tikzpicture}[x=1mm,y=1mm,font=\sffamily\footnotesize]"]
def bar(y, a, b, fill, text, tc="white"):
    o.append(rf"\filldraw[draw=white,fill={fill},line width=.8pt] ({X(a):.2f},{y}) rectangle ({X(b):.2f},{y + 8});")
    o.append(rf"\node[text={tc}] at ({(X(a) + X(b)) / 2:.2f},{y + 4}) {{{text}}};")
bar(13, 0, .25, "jade!55", r"at least $2^{-n}$", "ink"); bar(13, .25, .62, "warm", "can be $0$", "clay")
bar(0, 0, .25, "jade!55", r"at least $2^{-n}$", "ink"); bar(0, .25, .5, "jade", r"at least $40^{-n}$"); bar(0, .5, .62, "warm", "can be $0$", "clay")
o.append(r"\node[left,align=right,text=ink] at (-1,17) {load at most $s$\\on average};")
o.append(r"\node[left,align=right,text=ink] at (-1,4) {load at most $s$\\at every value};")
for s, t in ((0, "0"), (.25, r"\frac14"), (.5, r"\frac12")):
    o.append(rf"\draw[muted,line width=.4pt] ({X(s):.2f},-1)--({X(s):.2f},-2.6) node[below,text=ink] {{${t}$}};")
o.append(rf"\node[below,text=ink] at ({X(.6):.2f},-2.6) {{$s$}};")
write("fig-scale.tex", o + [r"\end{tikzpicture}"])

# Figure 3: samples of the round table with three people, d = 8
d, K = 8, 2
M = 2 * d - 2 * K
for seed in range(10**6):
    g = random.Random(seed); u = [[g.randrange(2) for _ in range(M)] for _ in range(3)]
    load = lambda i, v: u[(i + 1) % 3].count(0) if v else u[(i - 1) % 3].count(1)
    crowded = [(i, v) for i in range(3) for v in (0, 1) if load(i, v) > d]
    if crowded == [(0, 1)]: break
assert all(load(i, v) <= d for i in range(3) for v in (0, 1) if (i, v) != (0, 1))
print("figure 3: seed", seed, "loads", {(i + 1, v): load(i, v) for i in range(3) for v in (0, 1)})
o = [r"\begin{tikzpicture}[x=1mm,y=1mm,font=\sffamily\footnotesize]"]
px, py = lambda k: 6.6 * k, lambda i: -13 * i
src = (1, u[1].index(1))                                             # one right-looking sample of row 2
for k, v in enumerate(u[2]):
    if v == 0: o.append(rf"\draw[clay!70,line width=.5pt] ({px(src[1]):.1f},{py(1) - 2.7:.1f})--({px(k):.1f},{py(2) + 2.7:.1f});")
for i in range(3):
    o.append(rf"\node[left,text=muted] at (-4.5,{py(i)}) {{$X_{i + 1}$}};")
    for k in range(2 * d):
        if k >= M:
            o.append(rf"\draw[thinrule,line width=.6pt,dashed] ({px(k):.1f},{py(i)}) circle (2.6);"); continue
        v = u[i][k]; bad = (i, v) in crowded
        o.append(rf"\{'draw[clay,line width=.6pt]' if bad else 'fill[jade]'} ({px(k):.1f},{py(i)}) circle (2.6);")
        o.append(rf"\draw[{'-' if 0 else ''}{{Stealth[length=4pt]}}-,{'clay' if bad else 'white'},line width=.9pt] ({px(k) + (1.7 if v else -1.7):.1f},{py(i)})--({px(k) - (1.6 if v else -1.6):.1f},{py(i)});")
write("fig-samples.tex", o + [r"\end{tikzpicture}"])

# Figure 4: six rows of five labels
m = 3; R = rows(m)
o = [r"\begin{tikzpicture}[x=1mm,y=1mm,font=\sffamily\bfseries\small]"]
for i, r in enumerate(R):
    col, line = divmod(i, m); x0, y0 = 62 * col, -8.2 * line
    o.append(rf"\node[left,text=muted,font=\sffamily\footnotesize] at ({x0 - 4},{y0}) {{$X_{i + 1}$}};")
    for k, (c, s) in enumerate(sorted(r, key=lambda t: (t[0] != r[0][0], t))):
        st = "fill=ink,draw=ink,text=white" if s else "fill=white,draw=ink,text=ink"
        o.append(rf"\node[circle,{st},line width=.7pt,inner sep=0pt,minimum size=6.2mm] at ({x0 + 7.6 * k:.1f},{y0}) {{{c}}};")
write("fig-rows.tex", o + [r"\end{tikzpicture}"])
