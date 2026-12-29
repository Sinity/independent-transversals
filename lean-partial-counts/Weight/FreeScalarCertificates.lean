/-!
# Integer certificates for the free-row scalar comparisons

No imports. The connection to real inequalities is proved in the box and
sign modules. Coefficients are in ascending powers of x (outer list) and
y (inner list). Powers of 1+x and 1+y in the denominator are tracked by
i and j. Every upper box endpoint is increased by one millionth.
-/

namespace Weight.FreeScalar.Box

def plus {α} (a : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | x :: p, y :: q => a x y :: plus a p q

def times {α} (z : α) (a m : α → α → α) : List α → List α → List α
  | [], _ => []
  | x :: p, q => plus a (q.map (m x)) (z :: times z a m p q)

abbrev Uni := List Int
abbrev Poly := List Uni

def uadd : Uni → Uni → Uni := plus (· + ·)
def umul : Uni → Uni → Uni := times 0 (· + ·) (· * ·)
def add : Poly → Poly → Poly := plus uadd
def mul : Poly → Poly → Poly := times [] uadd umul

def liftX : Nat → Poly → Poly
  | 0, p => p
  | n+1, p => let q := liftX n p; add q ([] :: q)

def liftY : Nat → Poly → Poly
  | 0, p => p
  | n+1, p => let q := liftY n p; add q (q.map (0 :: ·))

def scale (k : Int) (p : Poly) : Poly := p.map fun r => r.map (k * ·)

structure Form where
  p : Poly
  i : Nat
  j : Nat
  d : Nat
  hd : 0 < d

instance : NatCast Form where
  natCast n := ⟨[[n]], 0, 0, 1, by decide⟩

instance : Mul Form where
  mul a b := ⟨mul a.p b.p, a.i+b.i, a.j+b.j, a.d*b.d, Nat.mul_pos a.hd b.hd⟩

instance : Add Form where
  add a b := ⟨add (scale b.d (liftX (b.i-a.i) (liftY (b.j-a.j) a.p)))
    (scale a.d (liftX (a.i-b.i) (liftY (a.j-b.j) b.p))),
    max a.i b.i, max a.j b.j, a.d*b.d, Nat.mul_pos a.hd b.hd⟩

instance : Neg Form where
  neg a := ⟨scale (-1) a.p, a.i, a.j, a.d, a.hd⟩

instance : Sub Form where
  sub a b := a + -b

def C (n d : Nat) (hd : 0 < d := by decide) : Form := ⟨[[n]], 0, 0, d, hd⟩
def X (l h d : Nat) (hd : 0 < d := by decide) : Form := ⟨[[l],[h]], 1, 0, d, hd⟩
def Y (l h d : Nat) (hd : 0 < d := by decide) : Form := ⟨[[l,h]], 0, 1, d, hd⟩

def good (p : Form) : Bool := p.p.all fun r => r.all fun n => decide (0 ≤ n)

/- The following formulas are shared literally by the coefficient computation
and the real inequalities. The local instances interpret literals by NatCast. -/
section
variable {R : Type} [Add R] [Mul R] [Sub R] [NatCast R]
local instance (n : Nat) : OfNat R n := ⟨Nat.cast n⟩

def pd (s : R) := 60+24*s+3*s*s
def pn (s : R) := 60-36*s+9*s*s-s*s*s
def pu (c v : R) := c*(60-6*(c*v)+(c*v)*(c*v))

def prim (slope : Bool) (l h r d t fee cap cost k B q v b : R) :=
  let L := l+(1-v)
  let M := L+(1+v)*b
  let N := l+1+b
  let J := (1-v*v)*b
  let dx := L*M*pd (t*v)
  let x := 2*r*J*pn (t*v)
  let A := l*N+2*(l+b)
  let Z := l*dx+x
  let T := (Z+4*k*v*v*x)*pd (d*v)+2*l*pn (d*v)*M*pd (t*v)
  let H := h*M*pd (t*v)*pu d v*N + J*pu t v*pd (d*v)*N -
    r*(l+2*b)*L*pd (t*v)*pd (d*v) - 2*k*v*x*pd (d*v)*N
  let D := A*T
  let W := (q*(2-v-k*v)-fee)*D-B*H
  if slope then (W+cap*D)*8*Z - cost*B*dx*D else W
end
section
variable {R : Type} [Add R] [Mul R] [Sub R] [NatCast R]
local instance (n : Nat) : OfNat R n := ⟨Nat.cast n⟩

def row (l h p B base c m u b : R) :=
  let n := (l+u)*(u*u+21*u*l+30*l*l)
  let d := l*(9*u*u+36*u*l+30*l*l)*(l+u+(2-u)*b)
  ((B*base+c*(1-u))*(h+2*b)+m*(2-u)*(p-b))*d - n*B*(h+2*b)
end

def rowBox (B base c m u b : Form) :=
  row (C 2173 10000) (C 2204 10000) (C 37 100) B base c m u b

def primBox (slope : Bool) (k B q v b : Form) := prim slope (C 2173 10000)
    (C 2204 10000) (C 99 100) (C 136 100) (C 4603 1000)
    (C 26 1000) (C 1096 1000) (C 2603 1000) k B q v b

def axis (l h : Nat) := X (1000*l) (1000*h+1) 1000000
def axis' (l h : Nat) := Y (1000*l) (1000*h+1) 1000000

def floors (b M : Form) := good (rowBox (C 1 1) M (C 0 1) (C 0 1) (axis 0 400) b) &&
  good (rowBox (C 1 1) M (C 0 1) (C 0 1) (axis 400 1000) b)

def rows (B base c m : Form) (u l h : Nat) :=
  good (rowBox B base c m (axis 0 u) (axis' 21 l)) &&
  good (rowBox B base c m (axis 0 u) (axis' l h)) &&
  good (rowBox B base c m (axis 0 u) (axis' h 370))

def primary (k B q : Form) (b : Nat) :=
  good (primBox false k B q (axis 0 450) (axis' 21 b)) &&
  good (primBox true k B q (axis 0 450) (axis' 21 b))

theorem floor21 : floors (C 21 1000) (C 3857 1000) = true := by decide +kernel
theorem floor540 : floors (C 54 100) (C 123 100) = true := by decide +kernel
theorem floor290 : floors (C 29 100) (C 155 100) = true := by decide +kernel
theorem floor210 : floors (C 21 100) (C 177 100) = true := by decide +kernel

theorem secondary : rows (C 1 1) (C 136 100) (C 0 1) (C 95 100) 450 100 240 = true := by
  decide +kernel

theorem diffuseEarly :
    rows (C 10924 10000) (C 829 1000) (C 1564560 1000000) (C 695360 1000000)
      550 170 250 = true := by decide +kernel

theorem diffuseLate :
    rows (C 9684 10000) (C 983 1000) (C 938736 1000000) (C 695360 1000000)
      550 170 250 = true := by decide +kernel

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem early0 : primary (C 0 1) (C 10924 10000) (C 90 100) 550 = true := by decide +kernel
theorem early1 : primary (C 1 1) (C 10924 10000) (C 90 100) 550 = true := by decide +kernel
theorem late0 : primary (C 0 1) (C 9684 10000) (C 54 100) 377 = true := by decide +kernel
theorem late1 : primary (C 1 1) (C 9684 10000) (C 54 100) 377 = true := by decide +kernel

end

end Weight.FreeScalar.Box
