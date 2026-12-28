import Integral.Price
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! From the two-helper estimates to the mean omitted potential. A finite set U of
labels in rows I, with masses, blockers, omitted values r and replacement values V. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Integral
open Finset

structure Rows (I U : Type*) where
  row : U → I
  μ : U → ℝ
  B : U → Finset I
  r : I → ℝ
  V : U → ℝ

variable {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]
namespace Rows
variable (R : Rows I U)

/-- Free mass, excess and helper mass of a row. -/
def f (i : I) : ℝ := ∑ u with R.row u = i, if R.B u = ∅ then R.μ u else 0
def x (i : I) : ℝ := max (R.f i - 1) 0
def X (u : U) : ℝ := if (R.B u).card = 1 then ∑ k ∈ R.B u, R.x k else 0
def h (i : I) : ℝ := ∑ u with R.row u = i, R.μ u * R.X u

/-- What the graph argument has to supply at a minimizer (Section 5 of the paper). -/
structure Helped (t : ℝ) : Prop where
  mass_nonneg : ∀ u, 0 ≤ R.μ u
  mass_two : ∀ i, ∑ u with R.row u = i, R.μ u = 2
  load : ∀ k, ∑ u with k ∈ R.B u, R.μ u ≤ 1
  mean : ∀ i, ∑ u with R.row u = i, R.μ u * R.V u ≤ (2+t) * R.r i
  nonneg : ∀ i, 0 ≤ R.r i
  floor : ∀ u, R.r (R.row u) ≤ R.V u
  free : ∀ u, R.B u = ∅ → 1 ≤ R.V u
  single : ∀ u k, R.B u = {k} → R.x k / (R.x k + t) ≤ R.V u ∧
    (R.f k - 1 + R.h k / (1+t)) / (1+t) ≤ R.V u
  double : ∀ u j k, j ≠ k → R.B u = {j, k} → 1 < R.x j + R.x k →
    (R.x j + R.x k - 1) / (1 + 4*t + 2*t^2) ≤ R.V u

/-- The scalar certificate at t and level l. -/
structure Level (t l : ℝ) : Prop where
  low : 0 ≤ 3*l-2
  le_one : l ≤ 1
  pair : (3*l-2)*(1+t) ≤ 2
  price : ∀ f, 0 ≤ f → f < 1 → ∃ p, 0 ≤ p ∧ p ≤ 3*l-2 ∧ Knots t l p f

def y (t : ℝ) (i : I) : ℝ := max (R.h i - (1+t) * max (1 - R.f i) 0) 0
def bumpAt (t s : ℝ) : ℝ := 2*t*(s*(1-s)/(1+t+s))
def P (t l : ℝ) (i : I) : ℝ :=
  2*(1+t) + l - 2*l*R.x i - (3*l-2)*R.y t i + bumpAt t (R.x i)
def Y (t : ℝ) (u : U) : ℝ :=
  if (R.B u).card = 1 then ∑ k ∈ R.B u, R.y t k
  else if (R.B u).card = 2 then max (∑ k ∈ R.B u, R.x k - 1 - 2*t) 0 else 0
def cost (t l : ℝ) (u : U) : ℝ := 2*l*R.X u + (3*l-2)*R.Y t u - bumpAt t (R.X u)

variable {R} {t l : ℝ}

theorem f_nonneg (H : R.Helped t) (i : I) : 0 ≤ R.f i :=
  sum_nonneg fun u _ => by split <;> simp [H.mass_nonneg]

theorem split (H : R.Helped t) (i : I) :
    ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u) = 2 - R.f i := by
  rw [← H.mass_two i, f, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by split <;> simp

/-- Linear combinations of sums over the blocked labels of a row. -/
theorem blocked_sum (H : R.Helped t) (i : I) (a b c : ℝ) (g k : U → ℝ) :
    ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * (a * g u + b * k u + c)) =
      a * ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * g u) +
      b * ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * k u) + c * (2 - R.f i) := by
  rw [← split H i, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by split <;> ring

theorem f_le (H : R.Helped t) (i : I) : R.f i ≤ 2 := by
  have := split H i
  have : 0 ≤ ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u) :=
    sum_nonneg fun u _ => by split <;> simp [H.mass_nonneg]
  linarith

theorem x_nonneg (i : I) : 0 ≤ R.x i := le_max_right _ _
theorem x_le (H : R.Helped t) (i : I) : R.x i ≤ 1 :=
  max_le (by linarith [f_le H i]) zero_le_one

theorem X_bounds (H : R.Helped t) (u : U) : 0 ≤ R.X u ∧ R.X u ≤ 1 := by
  unfold X
  split
  · rename_i h
    obtain ⟨k, hk⟩ := card_eq_one.mp h
    rw [hk, sum_singleton]
    exact ⟨x_nonneg k, x_le H k⟩
  · simp

theorem h_le (H : R.Helped t) (i : I) : R.h i ≤ 2 - R.f i := by
  rw [← split H i]
  refine sum_le_sum fun u _ => ?_
  split
  · rename_i e
    simp [X, e]
  · exact mul_le_of_le_one_right (H.mass_nonneg u) (X_bounds H u).2

theorem h_nonneg (H : R.Helped t) (i : I) : 0 ≤ R.h i :=
  sum_nonneg fun u _ => mul_nonneg (H.mass_nonneg u) (X_bounds H u).1

theorem y_nonneg (i : I) : 0 ≤ R.y t i := le_max_right _ _

theorem xy_le (ht : 0 < t) (H : R.Helped t) (i : I) : R.x i + R.y t i ≤ 1 := by
  have h1 := h_le H i
  have h2 := f_le H i
  unfold x y
  rcases le_total 1 (R.f i) with c | c
  · rw [max_eq_left (by linarith : 0 ≤ R.f i - 1), max_eq_right (by linarith : 1 - R.f i ≤ 0)]
    rw [mul_zero, sub_zero, max_eq_left (h_nonneg H i)]
    linarith
  · rw [max_eq_right (by linarith : R.f i - 1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - R.f i),
      zero_add]
    exact max_le (by nlinarith) zero_le_one

theorem bump_nonneg (ht : 0 < t) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ bumpAt t s := by
  have : 0 ≤ 1 - s := by linarith
  unfold bumpAt
  positivity

theorem P_lower (ht : 0 < t) (H : R.Helped t) (C : Level t l) (i : I) :
    2*(1+t) + l - l*(1 + R.x i) ≤ R.P t l i := by
  have a := bump_nonneg ht (x_nonneg (R := R) i) (x_le H i)
  have b := xy_le ht H i
  have e := x_nonneg (R := R) i
  have d := y_nonneg (R := R) (t := t) i
  unfold P
  nlinarith [mul_nonneg C.low (sub_nonneg.mpr b), mul_nonneg (sub_nonneg.mpr C.le_one)
    (show 0 ≤ 1 - R.x i by linarith [x_le H i])]

theorem P_nonneg (ht : 0 < t) (H : R.Helped t) (C : Level t l) (i : I) : 0 ≤ R.P t l i := by
  have := P_lower ht H C i
  have := x_le H i
  have := C.le_one
  have := C.low
  nlinarith

theorem X_one {u : U} {k : I} (h : R.B u = {k}) : R.X u = R.x k := by simp [X, h]
theorem Y_one {u : U} {k : I} (h : R.B u = {k}) : R.Y t u = R.y t k := by simp [Y, h]
theorem X_two {u : U} {j k : I} (n : j ≠ k) (h : R.B u = {j, k}) : R.X u = 0 := by
  simp [X, h, card_pair n]
theorem Y_two {u : U} {j k : I} (n : j ≠ k) (h : R.B u = {j, k}) :
    R.Y t u = max (R.x j + R.x k - 1 - 2*t) 0 := by simp [Y, h, card_pair n, sum_pair n]
theorem X_many {u : U} (h : (R.B u).card ≠ 1) : R.X u = 0 := by simp [X, h]
theorem Y_many {u : U} (h : (R.B u).card ≠ 1) (h' : (R.B u).card ≠ 2) : R.Y t u = 0 := by
  simp [Y, h, h']
theorem bump_zero : bumpAt t 0 = 0 := by simp [bumpAt]

/-- Every blocked label is paid for by its blockers. -/
theorem paid (ht : 0 < t) (H : R.Helped t) (C : Level t l) {u : U} (hu : R.B u ≠ ∅) :
    2*(1+t) + l - R.cost t l u ≤ ∑ k ∈ R.B u, R.P t l k := by
  have hc : 1 ≤ (R.B u).card := card_pos.mpr (ne_empty_iff_nonempty.mp hu)
  have l0 := C.low
  have l1 := C.le_one
  rcases (by omega : (R.B u).card = 1 ∨ (R.B u).card = 2 ∨ 3 ≤ (R.B u).card) with c | c | c
  · obtain ⟨k, hk⟩ := card_eq_one.mp c
    rw [cost, X_one hk, Y_one hk, hk, sum_singleton, P]
    linarith
  · obtain ⟨j, k, hjk, hB⟩ := card_eq_two.mp c
    have a := P_lower ht H C j
    have b := P_lower ht H C k
    have xj := x_le H j
    have xk := x_le H k
    rw [cost, X_two hjk hB, Y_two hjk hB, hB, sum_pair hjk, bump_zero]
    have m1 := le_max_left (R.x j + R.x k - 1 - 2*t) 0
    have m2 := le_max_right (R.x j + R.x k - 1 - 2*t) 0
    rcases le_total (R.x j + R.x k) (1+2*t) with s | s
    · nlinarith [mul_nonneg l0 m2]
    · nlinarith [mul_le_mul_of_nonneg_left m1 l0]
  · have low (k : I) (_ : k ∈ R.B u) : 2*(1+t) - l ≤ R.P t l k := by
      have := P_lower ht H C k
      have := x_le H k
      nlinarith
    have s := card_nsmul_le_sum (R.B u) _ _ low
    rw [nsmul_eq_mul] at s
    have c' : (3:ℝ) ≤ (R.B u).card := by exact_mod_cast c
    rw [cost, X_many (by omega), Y_many (by omega) (by omega), bump_zero]
    nlinarith

theorem V_nonneg (H : R.Helped t) (u : U) : 0 ≤ R.V u := (H.nonneg _).trans (H.floor u)

theorem V_bounds (ht : 0 < t) (H : R.Helped t) (u : U) :
    0 ≤ R.Y t u ∧ R.X u + R.Y t u ≤ 1 ∧ R.X u / (R.X u + t) ≤ R.V u ∧
      R.X u / (1+t) + R.Y t u / (1+t)^2 ≤ R.V u := by
  have v0 := V_nonneg H u
  by_cases c : (R.B u).card = 1
  · obtain ⟨k, hk⟩ := card_eq_one.mp c
    rw [X_one hk, Y_one hk]
    refine ⟨y_nonneg k, xy_le ht H k, (H.single u k hk).1, ?_⟩
    have s := (H.single u k hk).2
    have h0 := h_nonneg H k
    unfold x y
    rcases le_total 1 (R.f k) with e | e
    · rw [max_eq_left (by linarith : 0 ≤ R.f k - 1), max_eq_right (by linarith : 1 - R.f k ≤ 0),
        mul_zero, sub_zero, max_eq_left h0]
      convert s using 1
      field_simp
    · rw [max_eq_right (by linarith : R.f k - 1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - R.f k),
        zero_div, zero_add]
      rcases le_total (R.h k - (1+t)*(1-R.f k)) 0 with q | q
      · rw [max_eq_right q, zero_div]; exact v0
      · rw [max_eq_left q]
        convert s using 1
        field_simp
        ring
  by_cases d : (R.B u).card = 2
  · obtain ⟨j, k, hjk, hB⟩ := card_eq_two.mp d
    have xj := x_le H j
    have xk := x_le H k
    rw [X_two hjk hB, Y_two hjk hB, zero_div, zero_div, zero_add, zero_add]
    refine ⟨le_max_right _ _, max_le (by linarith) zero_le_one, v0, ?_⟩
    rcases le_total (R.x j + R.x k - 1 - 2*t) 0 with q | q
    · rw [max_eq_right q, zero_div]; exact v0
    · rw [max_eq_left q]
      refine le_trans ?_ (H.double u j k hjk hB (by linarith))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have t2 : t ≤ 1/2 := by linarith
      nlinarith [mul_nonneg q (show 0 ≤ 2 - (R.x j + R.x k) by linarith),
        mul_nonneg ht.le (show 0 ≤ 2 - (R.x j + R.x k) by linarith), sq_nonneg t,
        mul_nonneg (sq_nonneg t) (show 0 ≤ 2 - (R.x j + R.x k) by linarith), pow_pos ht 3,
        mul_nonneg (pow_pos ht 3).le (show 0 ≤ 2 - (R.x j + R.x k) by linarith),
        mul_nonneg ht.le q, mul_nonneg (sq_nonneg t) q]
  · rw [X_many c, Y_many c d]
    norm_num
    exact v0

theorem r_floor (ht : 0 < t) (H : R.Helped t) (i : I) : R.f i / (R.f i + t) ≤ R.r i := by
  have f0 := f_nonneg H i
  rw [div_le_iff₀ (by linarith)]
  have s := H.mean i
  have : R.f i + (2 - R.f i) * R.r i ≤ ∑ u with R.row u = i, R.μ u * R.V u := by
    rw [← split H i, f, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have hu' := (mem_filter.mp hu).2
    split
    · rename_i e
      nlinarith [H.free u e, H.mass_nonneg u]
    · have := H.floor u
      rw [hu'] at this
      nlinarith [H.mass_nonneg u]
  linarith

/-- The inequality (17) in one row, multiplied by 2(1+t). -/
theorem row_ineq (ht : 0 < t) (H : R.Helped t) (C : Level t l) (i : I) :
    (2*(1+t) + l) * R.f i + ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.cost t l u)
      + R.P t l i - (2*(1+t) + l) ≤ 2*(1+t)*((2+t)*R.r i) := by
  have l0 := C.low
  have l1 := C.le_one
  have f0 := f_nonneg H i
  have f2 := f_le H i
  have rf := r_floor ht H i
  have hh := h_le H i
  have hsum : R.h i = ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.X u) :=
    sum_congr rfl fun u _ => by
      split
      · rename_i e; simp [X, e]
      · rfl
  rcases le_or_gt 1 (R.f i) with c | c
  · have bd : ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.cost t l u) ≤
        (2*l-(3*l-2)) * R.h i + (3*l-2) * (2 - R.f i) := by
      rw [hsum, ← split H i, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      split
      · simp
      · have a := V_bounds ht H u
        have b := bump_nonneg ht (X_bounds H u).1 (X_bounds H u).2
        have : R.cost t l u ≤ (2*l-(3*l-2))*R.X u + (3*l-2) := by
          unfold cost
          nlinarith [mul_nonneg l0 (sub_nonneg.mpr a.2.1)]
        have := mul_le_mul_of_nonneg_left this (H.mass_nonneg u)
        linarith
    have ex : R.x i = R.f i - 1 := max_eq_left (by linarith)
    have ey : R.y t i = R.h i := by
      unfold y
      rw [max_eq_right (by linarith : 1 - R.f i ≤ 0), mul_zero, sub_zero,
        max_eq_left (h_nonneg H i)]
    have key : (2*(1+t)+l)*R.f i + (2-l)*(2-R.f i) - 2*l*(R.f i - 1) + bumpAt t (R.f i - 1) =
        2*(1+t)*((2+t)*(R.f i/(R.f i + t))) := by
      unfold bumpAt
      have : R.f i + t ≠ 0 := by linarith
      have : 1 + t + (R.f i - 1) = R.f i + t := by ring
      rw [this]
      field_simp
      ring
    have rr := mul_le_mul_of_nonneg_left rf (show 0 ≤ 2*(1+t)*(2+t) by positivity)
    unfold P
    rw [ex, ey]
    nlinarith [mul_nonneg (sub_nonneg.mpr l1) (sub_nonneg.mpr hh)]
  · obtain ⟨p, p0, pJ, K⟩ := C.price (R.f i) f0 c
    have ex : R.x i = 0 := max_eq_right (by linarith)
    have pt : ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
        R.μ u * ((2-R.f i)*(R.cost t l u - 2*(1+t)*R.V u) + l*R.f i)) ≤
        ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
          R.μ u * (p*((2-R.f i)*R.X u-(1+t)*(1-R.f i)))) := by
      refine sum_le_sum fun u hu => ?_
      split
      · rfl
      · have a := V_bounds ht H u
        have fl := H.floor u
        rw [(mem_filter.mp hu).2] at fl
        have q := price_point ht l0 C.pair f0 c K (X_bounds H u).1 a.2.1 (rf.trans fl) a.2.2.1
          a.2.2.2 a.1
        refine mul_le_mul_of_nonneg_left ?_ (H.mass_nonneg u)
        unfold cost bumpAt
        linarith
    have e1 : ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
          R.μ u * (p*((2-R.f i)*R.X u-(1+t)*(1-R.f i)))) =
        (2-R.f i)*(p*(R.h i - (1+t)*(1-R.f i))) := by
      have q := blocked_sum H i ((2-R.f i)*p) 0 (-(p*((1+t)*(1-R.f i)))) R.X R.X
      rw [← hsum] at q
      rw [show (2-R.f i)*(p*(R.h i - (1+t)*(1-R.f i))) =
        (2-R.f i)*p*R.h i + 0*R.h i + -(p*((1+t)*(1-R.f i)))*(2-R.f i) by ring, ← q]
      exact sum_congr rfl fun u _ => by split <;> ring
    have e2 : ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
        R.μ u * ((2-R.f i)*(R.cost t l u - 2*(1+t)*R.V u) + l*R.f i)) =
        (2-R.f i)*(∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.cost t l u)
          - 2*(1+t)*(∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.V u))
          + l*R.f i) := by
      have q := blocked_sum H i (2-R.f i) (-((2-R.f i)*(2*(1+t)))) (l*R.f i) (R.cost t l) R.V
      refine Eq.trans ?_ (q.trans (by ring))
      exact sum_congr rfl fun u _ => by split <;> ring
    rw [e1, e2] at pt
    have pt' := le_of_mul_le_mul_left pt (by linarith : 0 < 2 - R.f i)
    have mn : R.f i + ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.V u) ≤
        (2+t)*R.r i := by
      refine le_trans ?_ (H.mean i)
      rw [f, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      split
      · rename_i e
        nlinarith [H.free u e, H.mass_nonneg u]
      · simp
    have yy : p*(R.h i - (1+t)*(1-R.f i)) ≤ (3*l-2)*R.y t i := by
      unfold y
      rw [max_eq_left (by linarith : 0 ≤ 1 - R.f i)]
      have a := le_max_left (R.h i - (1+t)*(1-R.f i)) 0
      have b := le_max_right (R.h i - (1+t)*(1-R.f i)) 0
      exact (mul_le_mul_of_nonneg_left a p0).trans (mul_le_mul_of_nonneg_right pJ b)
    have e0 : bumpAt t 0 = 0 := by simp [bumpAt]
    unfold P
    rw [ex, e0]
    have mm := mul_le_mul_of_nonneg_left mn (show 0 ≤ 2*(1+t) by linarith)
    linarith

/-- The profile: at a certified level the mean omitted value is at least (1+l/(2(1+t)))/(2+t). -/
theorem mean_ge (ht : 0 < t) (H : R.Helped t) (C : Level t l) :
    (Fintype.card I : ℝ) * ((l/2)/(1+t) + (1-l/2)/(2+t)) ≤ ∑ i, R.r i := by
  have s := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => row_ineq ht H C i
  have pay : ∑ i, ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
      R.μ u * (2*(1+t) + l - ∑ k ∈ R.B u, R.P t l k)) ≤
      ∑ i, ∑ u with R.row u = i, (if R.B u = ∅ then 0 else R.μ u * R.cost t l u) := by
    refine sum_le_sum fun i _ => sum_le_sum fun u _ => ?_
    split
    · rfl
    · rename_i e
      exact mul_le_mul_of_nonneg_left (by linarith [paid ht H C e]) (H.mass_nonneg u)
  have e1 : ∑ i, ∑ u with R.row u = i, (if R.B u = ∅ then 0 else
      R.μ u * (2*(1+t) + l - ∑ k ∈ R.B u, R.P t l k)) =
      (2*(1+t)+l) * ∑ i, (2 - R.f i) - ∑ k, (∑ u with k ∈ R.B u, R.μ u) * R.P t l k := by
    have a : ∑ k, (∑ u with k ∈ R.B u, R.μ u) * R.P t l k =
        ∑ i, ∑ u with R.row u = i, R.μ u * ∑ k ∈ R.B u, R.P t l k := by
      rw [sum_fiberwise]
      simp only [sum_mul, mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [a, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← split H i, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    split
    · rename_i e; simp [e]
    · ring
  have ld : ∑ k, (∑ u with k ∈ R.B u, R.μ u) * R.P t l k ≤ ∑ k, R.P t l k :=
    sum_le_sum fun k _ => mul_le_of_le_one_left (P_nonneg ht H C k) (H.load k)
  rw [e1] at pay
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul] at s pay
  have fin : (Fintype.card I : ℝ) * (2*(1+t)+l) ≤ 2*(1+t)*((2+t)*∑ i, R.r i) := by linarith
  have e : (l/2)/(1+t) + (1-l/2)/(2+t) = (2*(1+t)+l)/(2*(1+t)*(2+t)) := by
    field_simp
    ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end Rows
end Integral
