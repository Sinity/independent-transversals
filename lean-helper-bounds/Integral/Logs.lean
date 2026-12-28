import Integral.Tail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational enclosures of logarithms, evaluated by the kernel. -/
namespace Integral
open Finset

/-- Partial sum of the odd series for log((1+y)/(1-y)), n terms. -/
def series (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => series y n + 2 * y^(2*n+1) / (2*n+1)

/-- Multiples of 2^(-50). -/
def down (x : ℚ) : ℚ := (x * 2^50).floor / 2^50
def up (x : ℚ) : ℚ := -down (-x)

/-- Power of two removed. Any value is sound if the test in good passes. -/
def power (x : ℚ) : ℤ := (Nat.log2 x.num.natAbs : ℤ) - Nat.log2 x.den - 1
def mant (x : ℚ) : ℚ := x / 2 ^ power x
def ratio (x : ℚ) : ℚ := (mant x - 1) / (mant x + 1)
def good (x : ℚ) : Bool := decide (1 ≤ mant x)

def two (e : ℤ) (upper : Bool) : ℚ :=
  if (0 ≤ e) = upper then e * (6931471808/10^10) else e * (6931471803/10^10)

def lower (n : ℕ) (x : ℚ) : ℚ := down (two (power x) false + series (ratio x) n)
def upper (n : ℕ) (x : ℚ) : ℚ :=
  up (two (power x) true + series (ratio x) n +
    2 * ratio x ^ (2*n+1) / (1 - ratio x ^ 2))

theorem down_le (x : ℚ) : down x ≤ x := by
  unfold down
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  linarith [down_le (-x)]

theorem series_eq (y : ℚ) (n : ℕ) : ((series y n : ℚ) : ℝ) =
    2 * ∑ i ∈ range n, (y:ℝ)^(2*i+1) / (2*i+1) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih]
    simp only [series]
    push_cast
    ring

theorem two_bounds (e : ℤ) : ((two e false : ℚ):ℝ) ≤ e * Real.log 2 ∧
    e * Real.log 2 ≤ ((two e true : ℚ):ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold two
  by_cases h : 0 ≤ e
  · have h' : (0:ℝ) ≤ e := by exact_mod_cast h
    simp only [h]
    norm_num
    constructor <;> nlinarith
  · have h' : (e:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    simp only [h]
    norm_num
    constructor <;> nlinarith

theorem log_split {x : ℚ} (h : good x) : 0 < x ∧ (0:ℝ) ≤ ratio x ∧ ((ratio x : ℚ):ℝ) < 1 ∧
    Real.log x = power x * Real.log 2 + Real.log ((1 + ratio x) / (1 - ratio x)) := by
  simp only [good, decide_eq_true_eq] at h
  have pt : (0:ℚ) < 2 ^ power x := by positivity
  have hx : x = mant x * 2 ^ power x := by unfold mant; field_simp
  have hm : (0:ℚ) < mant x := by linarith
  have hr0 : 0 ≤ ratio x := div_nonneg (by linarith) (by linarith)
  have hr1 : ratio x < 1 := by unfold ratio; rw [div_lt_one (by linarith)]; linarith
  have e : (1 + ratio x) / (1 - ratio x) = mant x := by
    unfold ratio
    have : mant x + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨by rw [hx]; positivity, by exact_mod_cast hr0, by exact_mod_cast hr1, ?_⟩
  have e' : ((1:ℝ) + ratio x) / (1 - ratio x) = mant x := by exact_mod_cast e
  rw [e']
  have hx' : (x:ℝ) = mant x * 2 ^ power x := by
    have := congrArg (Rat.cast (K := ℝ)) hx
    rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at this
  have hm' : (0:ℝ) < mant x := by exact_mod_cast hm
  rw [hx', Real.log_mul hm'.ne' (by positivity), Real.log_zpow]
  ring

theorem lower_le {x : ℚ} (h : good x) (n : ℕ) : ((lower n x : ℚ):ℝ) ≤ Real.log x := by
  obtain ⟨_, h0, h1, e⟩ := log_split h
  have a : ((lower n x : ℚ):ℝ) ≤ ((two (power x) false + series (ratio x) n : ℚ):ℝ) := by
    exact_mod_cast down_le _
  refine a.trans ?_
  rw [e]
  push_cast
  rw [series_eq]
  have := Real.sum_range_le_log_div h0 h1 n
  linarith [(two_bounds (power x)).1]

theorem le_upper {x : ℚ} (h : good x) (n : ℕ) : Real.log x ≤ ((upper n x : ℚ):ℝ) := by
  obtain ⟨_, h0, h1, e⟩ := log_split h
  have a : ((two (power x) true + series (ratio x) n +
    2 * ratio x ^ (2*n+1) / (1 - ratio x ^ 2) : ℚ):ℝ) ≤ ((upper n x : ℚ):ℝ) := by
    exact_mod_cast le_up _
  refine le_trans ?_ a
  rw [e]
  push_cast
  rw [series_eq]
  have := Real.log_div_le_sum_range_add h0 h1 n
  rw [mul_div_assoc]
  linarith [(two_bounds (power x)).2]

/-- A combination of logarithms, as pairs coefficient, argument. -/
noncomputable def value (c : List (ℚ × ℚ)) : ℝ := (c.map fun p => (p.1:ℝ) * Real.log p.2).sum

def valueUpper (n : ℕ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (k, x) :: r => up (k * (if 0 ≤ k then upper n x else lower n x)) + valueUpper n r

theorem value_le (n : ℕ) (c : List (ℚ × ℚ)) (h : c.all fun p => good p.2) :
    value c ≤ (valueUpper n c : ℚ) := by
  induction c with
  | nil => simp [value, valueUpper]
  | cons p r ih =>
    obtain ⟨k, x⟩ := p
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih' := ih h.2
    have b : (k:ℝ) * Real.log x ≤ ((k * (if 0 ≤ k then upper n x else lower n x) : ℚ):ℝ) := by
      push_cast
      split
      · rename_i hk
        exact mul_le_mul_of_nonneg_left (le_upper h.1 n) (by exact_mod_cast hk)
      · rename_i hk
        exact mul_le_mul_of_nonpos_left (lower_le h.1 n) (by exact_mod_cast (not_le.mp hk).le)
    have u : ((k * (if 0 ≤ k then upper n x else lower n x) : ℚ):ℝ) ≤
        ((up (k * (if 0 ≤ k then upper n x else lower n x)) : ℚ):ℝ) := by
      exact_mod_cast le_up _
    simp only [value, List.map_cons, List.sum_cons, valueUpper] at ih' ⊢
    push_cast at *
    linarith

/-! Minus the tail at the start, as a combination of logarithms. -/
def primAt (s : ℚ) (P : List Atom) (t : ℚ) : List (ℚ × ℚ) :=
  P.map fun x => (s * (x.k / x.u), t / (x.u + x.v * t))
def finalAt (P : List Atom) : List (ℚ × ℚ) := P.map fun x => (-(x.k / x.u), 1 / x.v)

def costs (T : List Atom) : ℚ → List (ℚ × List Atom) → List (ℚ × ℚ)
  | a, [] => primAt 1 T a ++ finalAt T
  | a, (q, P) :: r => primAt 1 P a ++ primAt (-1) P q ++ costs T q r

theorem value_append (a b : List (ℚ × ℚ)) : value (a ++ b) = value a + value b := by
  simp [value]

theorem value_primAt (s : ℚ) (P : List Atom) (t : ℚ) : value (primAt s P t) = s * prim P t := by
  induction P with
  | nil => simp [value, primAt, prim]
  | cons x P ih =>
    simp only [value, primAt, prim, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem value_finalAt (P : List Atom) : value (finalAt P) = - final P := by
  induction P with
  | nil => simp [value, finalAt, final]
  | cons x P ih =>
    simp only [value, finalAt, final, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem tail_right {T : List Atom} {q : ℚ} {P} {r} : tail T ((q, P) :: r) q = tail T r q := by
  simp [tail]

theorem value_costs {T : List Atom} {r} : ∀ {a : ℚ}, valid T a r →
    value (costs T a r) = -tail T r a := by
  induction r with
  | nil =>
    intro a _
    simp only [costs, value_append, value_primAt, value_finalAt, tail]
    push_cast
    ring
  | cons x r ih =>
    obtain ⟨q, P⟩ := x
    intro a h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have haq : (a:ℝ) < q := by exact_mod_cast h.1.1.2
    simp only [costs, value_append, value_primAt, ih h.2, tail, haq, ite_true]
    push_cast
    ring

end Integral
