namespace Survivors
/-- Ten independent undirected edges, in lexicographic order. -/
structure Graph where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool

/-- Edges. -/
def b (g : Graph) : Nat :=
  g.e01.toNat + g.e02.toNat + g.e03.toNat + g.e04.toNat + g.e12.toNat + g.e13.toNat + g.e14.toNat + g.e23.toNat + g.e24.toNat + g.e34.toNat

/-- Matchings by omitted vertex. -/
def m (g : Graph) : Nat :=
  g.e01.toNat * g.e23.toNat + g.e02.toNat * g.e13.toNat + g.e03.toNat * g.e12.toNat +
  g.e01.toNat * g.e24.toNat + g.e02.toNat * g.e14.toNat + g.e04.toNat * g.e12.toNat +
  g.e01.toNat * g.e34.toNat + g.e03.toNat * g.e14.toNat + g.e04.toNat * g.e13.toNat +
  g.e02.toNat * g.e34.toNat + g.e03.toNat * g.e24.toNat + g.e04.toNat * g.e23.toNat +
  g.e12.toNat * g.e34.toNat + g.e13.toNat * g.e24.toNat + g.e14.toNat * g.e23.toNat

/-- Wedges by centre, leaves unordered. -/
def w (g : Graph) : Nat :=
  g.e01.toNat * g.e02.toNat + g.e01.toNat * g.e03.toNat + g.e01.toNat * g.e04.toNat + g.e02.toNat * g.e03.toNat + g.e02.toNat * g.e04.toNat + g.e03.toNat * g.e04.toNat +
  g.e01.toNat * g.e12.toNat + g.e01.toNat * g.e13.toNat + g.e01.toNat * g.e14.toNat + g.e12.toNat * g.e13.toNat + g.e12.toNat * g.e14.toNat + g.e13.toNat * g.e14.toNat +
  g.e02.toNat * g.e12.toNat + g.e02.toNat * g.e23.toNat + g.e02.toNat * g.e24.toNat + g.e12.toNat * g.e23.toNat + g.e12.toNat * g.e24.toNat + g.e23.toNat * g.e24.toNat +
  g.e03.toNat * g.e13.toNat + g.e03.toNat * g.e23.toNat + g.e03.toNat * g.e34.toNat + g.e13.toNat * g.e23.toNat + g.e13.toNat * g.e34.toNat + g.e23.toNat * g.e34.toNat +
  g.e04.toNat * g.e14.toNat + g.e04.toNat * g.e24.toNat + g.e04.toNat * g.e34.toNat + g.e14.toNat * g.e24.toNat + g.e14.toNat * g.e34.toNat + g.e24.toNat * g.e34.toNat

/-- Paths by middle edge i < k, distinct outer endpoints in order. -/
def ℓ (g : Graph) : Nat :=
  g.e02.toNat * g.e01.toNat * g.e13.toNat + g.e02.toNat * g.e01.toNat * g.e14.toNat + g.e03.toNat * g.e01.toNat * g.e12.toNat + g.e03.toNat * g.e01.toNat * g.e14.toNat + g.e04.toNat * g.e01.toNat * g.e12.toNat + g.e04.toNat * g.e01.toNat * g.e13.toNat +
  g.e01.toNat * g.e02.toNat * g.e23.toNat + g.e01.toNat * g.e02.toNat * g.e24.toNat + g.e03.toNat * g.e02.toNat * g.e12.toNat + g.e03.toNat * g.e02.toNat * g.e24.toNat + g.e04.toNat * g.e02.toNat * g.e12.toNat + g.e04.toNat * g.e02.toNat * g.e23.toNat +
  g.e01.toNat * g.e03.toNat * g.e23.toNat + g.e01.toNat * g.e03.toNat * g.e34.toNat + g.e02.toNat * g.e03.toNat * g.e13.toNat + g.e02.toNat * g.e03.toNat * g.e34.toNat + g.e04.toNat * g.e03.toNat * g.e13.toNat + g.e04.toNat * g.e03.toNat * g.e23.toNat +
  g.e01.toNat * g.e04.toNat * g.e24.toNat + g.e01.toNat * g.e04.toNat * g.e34.toNat + g.e02.toNat * g.e04.toNat * g.e14.toNat + g.e02.toNat * g.e04.toNat * g.e34.toNat + g.e03.toNat * g.e04.toNat * g.e14.toNat + g.e03.toNat * g.e04.toNat * g.e24.toNat +
  g.e01.toNat * g.e12.toNat * g.e23.toNat + g.e01.toNat * g.e12.toNat * g.e24.toNat + g.e13.toNat * g.e12.toNat * g.e02.toNat + g.e13.toNat * g.e12.toNat * g.e24.toNat + g.e14.toNat * g.e12.toNat * g.e02.toNat + g.e14.toNat * g.e12.toNat * g.e23.toNat +
  g.e01.toNat * g.e13.toNat * g.e23.toNat + g.e01.toNat * g.e13.toNat * g.e34.toNat + g.e12.toNat * g.e13.toNat * g.e03.toNat + g.e12.toNat * g.e13.toNat * g.e34.toNat + g.e14.toNat * g.e13.toNat * g.e03.toNat + g.e14.toNat * g.e13.toNat * g.e23.toNat +
  g.e01.toNat * g.e14.toNat * g.e24.toNat + g.e01.toNat * g.e14.toNat * g.e34.toNat + g.e12.toNat * g.e14.toNat * g.e04.toNat + g.e12.toNat * g.e14.toNat * g.e34.toNat + g.e13.toNat * g.e14.toNat * g.e04.toNat + g.e13.toNat * g.e14.toNat * g.e24.toNat +
  g.e02.toNat * g.e23.toNat * g.e13.toNat + g.e02.toNat * g.e23.toNat * g.e34.toNat + g.e12.toNat * g.e23.toNat * g.e03.toNat + g.e12.toNat * g.e23.toNat * g.e34.toNat + g.e24.toNat * g.e23.toNat * g.e03.toNat + g.e24.toNat * g.e23.toNat * g.e13.toNat +
  g.e02.toNat * g.e24.toNat * g.e14.toNat + g.e02.toNat * g.e24.toNat * g.e34.toNat + g.e12.toNat * g.e24.toNat * g.e04.toNat + g.e12.toNat * g.e24.toNat * g.e34.toNat + g.e23.toNat * g.e24.toNat * g.e04.toNat + g.e23.toNat * g.e24.toNat * g.e14.toNat +
  g.e03.toNat * g.e34.toNat * g.e14.toNat + g.e03.toNat * g.e34.toNat * g.e24.toNat + g.e13.toNat * g.e34.toNat * g.e04.toNat + g.e13.toNat * g.e34.toNat * g.e24.toNat + g.e23.toNat * g.e34.toNat * g.e04.toNat + g.e23.toNat * g.e34.toNat * g.e14.toNat

/-- Wedges with complementary edge, in the order of w. -/
def j (g : Graph) : Nat :=
  g.e01.toNat * g.e02.toNat * g.e34.toNat + g.e01.toNat * g.e03.toNat * g.e24.toNat + g.e01.toNat * g.e04.toNat * g.e23.toNat + g.e02.toNat * g.e03.toNat * g.e14.toNat + g.e02.toNat * g.e04.toNat * g.e13.toNat + g.e03.toNat * g.e04.toNat * g.e12.toNat +
  g.e01.toNat * g.e12.toNat * g.e34.toNat + g.e01.toNat * g.e13.toNat * g.e24.toNat + g.e01.toNat * g.e14.toNat * g.e23.toNat + g.e12.toNat * g.e13.toNat * g.e04.toNat + g.e12.toNat * g.e14.toNat * g.e03.toNat + g.e13.toNat * g.e14.toNat * g.e02.toNat +
  g.e02.toNat * g.e12.toNat * g.e34.toNat + g.e02.toNat * g.e23.toNat * g.e14.toNat + g.e02.toNat * g.e24.toNat * g.e13.toNat + g.e12.toNat * g.e23.toNat * g.e04.toNat + g.e12.toNat * g.e24.toNat * g.e03.toNat + g.e23.toNat * g.e24.toNat * g.e01.toNat +
  g.e03.toNat * g.e13.toNat * g.e24.toNat + g.e03.toNat * g.e23.toNat * g.e14.toNat + g.e03.toNat * g.e34.toNat * g.e12.toNat + g.e13.toNat * g.e23.toNat * g.e04.toNat + g.e13.toNat * g.e34.toNat * g.e02.toNat + g.e23.toNat * g.e34.toNat * g.e01.toNat +
  g.e04.toNat * g.e14.toNat * g.e23.toNat + g.e04.toNat * g.e24.toNat * g.e13.toNat + g.e04.toNat * g.e34.toNat * g.e12.toNat + g.e14.toNat * g.e24.toNat * g.e03.toNat + g.e14.toNat * g.e34.toNat * g.e02.toNat + g.e24.toNat * g.e34.toNat * g.e01.toNat

/-- Stars by centre, three unordered leaves. -/
def s (g : Graph) : Nat :=
  g.e01.toNat * g.e02.toNat * g.e03.toNat + g.e01.toNat * g.e02.toNat * g.e04.toNat + g.e01.toNat * g.e03.toNat * g.e04.toNat + g.e02.toNat * g.e03.toNat * g.e04.toNat +
  g.e01.toNat * g.e12.toNat * g.e13.toNat + g.e01.toNat * g.e12.toNat * g.e14.toNat + g.e01.toNat * g.e13.toNat * g.e14.toNat + g.e12.toNat * g.e13.toNat * g.e14.toNat +
  g.e02.toNat * g.e12.toNat * g.e23.toNat + g.e02.toNat * g.e12.toNat * g.e24.toNat + g.e02.toNat * g.e23.toNat * g.e24.toNat + g.e12.toNat * g.e23.toNat * g.e24.toNat +
  g.e03.toNat * g.e13.toNat * g.e23.toNat + g.e03.toNat * g.e13.toNat * g.e34.toNat + g.e03.toNat * g.e23.toNat * g.e34.toNat + g.e13.toNat * g.e23.toNat * g.e34.toNat +
  g.e04.toNat * g.e14.toNat * g.e24.toNat + g.e04.toNat * g.e14.toNat * g.e34.toNat + g.e04.toNat * g.e24.toNat * g.e34.toNat + g.e14.toNat * g.e24.toNat * g.e34.toNat

example : let g : Graph := ⟨false,false,false,false,false,false,false,false,false,false⟩
          (b g, m g, w g, ℓ g, j g, s g) = (0,0,0,0,0,0) := by decide

def z (g : Graph) : Nat := if b g = 0 then 1 else 0

/-- Cleared denominators, moving every negative term across before using ℕ. -/
def valid (g : Graph) : Bool :=
  decide (6 + 6*m g + 4*w g ≤ 6*z g + 6*b g + 3*ℓ g + 4*j g + 2*s g)

set_option maxHeartbeats 4000000 in
theorem graph (g : Graph) :
    6 + 6*m g + 4*w g ≤ 6*z g + 6*b g + 3*ℓ g + 4*j g + 2*s g := by
  have check : ∀ a b c d e f h i k l : Bool, valid ⟨a,b,c,d,e,f,h,i,k,l⟩ = true := by
    decide +kernel
  cases g
  exact of_decide_eq_true (check _ _ _ _ _ _ _ _ _ _)

example : let g : Graph := ⟨true,true,true,true,true,true,true,true,true,true⟩
          (b g, m g, w g, ℓ g, j g, s g) = (10,15,30,60,30,20) := by decide
#print axioms graph
end Survivors
