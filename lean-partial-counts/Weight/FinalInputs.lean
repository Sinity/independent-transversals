import Weight.FreeProduct

/-! # Scalar inputs for the last loss interval

Each field of `Bounds` is an inequality over the reals. In particular there
are no hypotheses on a graph, row indices or the derivative of a count.
-/

noncomputable section
namespace Weight.Final
open FreeProduct

def f (z a x : ℝ) := (a-x)/(z+2*x)

def Budget (a p q X : ℝ) : Prop :=
  (a ≤ 436/1000 ∧ p ≤ 55/100 ∧ q = 9/10 ∧ X = 829/1000) ∨
  (a ≤ 374/1000 ∧ p ≤ 377/1000 ∧ q = 54/100 ∧ X = 983/1000)

def FloorCase (l M h : ℝ) : Prop :=
  (l = 21/1000 ∧ M = 3857/1000 ∧ h = 21/1000) ∨
  (l = 54/100 ∧ M = 123/100 ∧ h = 29/100) ∨
  (l = 29/100 ∧ M = 155/100 ∧ h = 21/100) ∨
  (l = 21/100 ∧ M = 177/100 ∧ h = 17/100)

/-- The hypotheses on the previous row mean, with its *unnormalized* error. -/
def Child (z p u b ε : ℝ) : Prop :=
  21/1000 ≤ b ∧ b ≤ p ∧ 37/100 ≤ p ∧ (2-u)*f z p b ≤ ε

/-- Scalar inequalities needed at vacancy z. -/
structure Bounds (z : ℝ) : Prop where
  price_floor : ∀ {l M h u b : ℝ}, FloorCase l M h → 0 ≤ u → u ≤ 1 → l ≤ b →
    price z u b ≤ u*M
  exp_floor : ∀ {l M h : ℝ}, FloorCase l M h → h ≤ Real.exp (-M)
  log_saving : ∀ {u : ℝ}, 0 ≤ u → u ≤ 45/100 →
    Real.log (1+u/z) ≤ 4603/1000*u - 4*u^2
  price_secondary : ∀ {p u b ε : ℝ}, Child z p u b ε → 0 ≤ u → u ≤ 45/100 →
    price z u b ≤ u*(136/100+95/100*ε)
  price_diffuse : ∀ {a p q X u b ε : ℝ}, Budget a p q X → 0 ≤ a →
    Child z p u b ε → 0 ≤ u → u ≤ 55/100 →
    price z u b ≤ u*(X+8*z/(2204/10000+2*a)*(4/10*ε+q*(1-u)))
  diffuse : ∀ {a p q X C S A : ℝ}, Budget a p q X → 0 ≤ a → 0 ≤ C →
    S ≤ X+8*z/(2204/10000+2*a)*C → Real.exp (-S) ≤ A → f z a A ≤ C
  dominant : ∀ {a p q X u b ε K E A : ℝ}, Budget a p q X → 0 ≤ a →
    Child z p u b ε → a = 1-1/(1+z+p) → 55/100 ≤ u → u ≤ 1 →
    0 ≤ K → K ≤ (1-u)^2 → 0 ≤ E → E ≤ 2*(137/100)*(1-u) →
    z/(z+u)*Real.exp (-(136/100*(1-u)+95/100*E)) +
      (alpha z u b-z/(z+u))*Real.exp (-(4603/1000*(1-u)))*(1+4*K) ≤ A →
    f z a A ≤ 4/10*(u*ε+E)+q*(1-u^2-K)

def Inputs : Prop := ∀ {z : ℝ}, 2173/10000 ≤ z → z ≤ 2204/10000 → Bounds z

end Weight.Final
