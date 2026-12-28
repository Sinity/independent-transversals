import Bounds

/-!
# The two-sided mean estimate

`mean_A`: if `W ≤ 4/(3+2u)`, `Z ≤ 4/(3+2v)` have means at most one, then `∬ f² W Z ≤ 2`.
-/

namespace Thick
open Finset
open scoped Classical
noncomputable section

namespace Link
variable {X Y : Type*} [Fintype X] [Fintype Y] (L : Link X Y)

/-- A weight below its cap can be raised to mean one if the mean of the cap is at least one. -/
lemma raise {α W K : X → ℝ} (α0 : ∀ x, 0 ≤ α x) (hW : ∀ x, W x ≤ K x)
    (m1 : ∑ x, α x * W x ≤ 1) (m2 : 1 ≤ ∑ x, α x * K x) :
    ∃ W' : X → ℝ, (∀ x, W x ≤ W' x) ∧ (∀ x, W' x ≤ K x) ∧ ∑ x, α x * W' x = 1 := by
  rcases eq_or_lt_of_le m1 with h | h
  · exact ⟨W, fun _ => le_rfl, hW, h⟩
  have d0 : 0 < ∑ x, α x * K x - ∑ x, α x * W x := by linarith
  set t := (1 - ∑ x, α x * W x) / (∑ x, α x * K x - ∑ x, α x * W x) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) d0.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one d0]; linarith
  refine ⟨fun x => W x + t * (K x - W x), fun x => ?_, fun x => ?_, ?_⟩
  · have := mul_nonneg t0 (sub_nonneg.2 (hW x)); simp only; linarith
  · have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 (hW x)); simp only; nlinarith
  · have e : ∀ x, α x * (W x + t * (K x - W x)) = α x * W x + t * (α x * K x - α x * W x) :=
      fun x => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    rw [ht, div_mul_cancel₀ _ d0.ne']; ring

lemma raise_cap {W : X → ℝ} (W1 : ∀ x, W x * (3 + 2 * L.u x) ≤ 4) (m : ∑ x, L.α x * W x ≤ 1) :
    ∃ W' : X → ℝ, (∀ x, W x ≤ W' x) ∧ (∀ x, W' x * (3 + 2 * L.u x) ≤ 4) ∧
      ∑ x, L.α x * W' x = 1 := by
  have p : ∀ x, 0 < 3 + 2 * L.u x := fun x => by linarith [L.u0 x]
  obtain ⟨W', h1, h2, h3⟩ := raise (K := fun x => 4 / (3 + 2 * L.u x)) L.α0
    (fun x => (le_div_iff₀ (p x)).2 (W1 x)) m (by
      conv_lhs => rw [← L.α1]
      refine sum_le_sum fun x _ => ?_
      have : 1 ≤ 4 / (3 + 2 * L.u x) := by rw [le_div_iff₀ (p x)]; linarith [L.u_le x]
      nlinarith [L.α0 x])
  exact ⟨W', h1, fun x => (le_div_iff₀ (p x)).1 (h2 x), h3⟩

namespace Pot
variable {L}
variable (P : L.Pot)

lemma f_sq (x : X) (y : Y) : P.f x y ^ 2 = P.f x y * (P.h x + P.c + P.z y) := by
  unfold f; linear_combination (P.h x + P.z y + P.c) ^ 2 * L.BB x y

lemma f_sq' (x : X) (y : Y) :
    P.f x y ^ 2 = (1 - L.B x y) * (P.h x + (P.z y + P.c)) ^ 2 := by
  unfold f; linear_combination (P.h x + P.z y + P.c) ^ 2 * L.BB x y

lemma sumsq : L.dbl (fun x y => P.f x y ^ 2) = 2 - P.c := by
  have e : ∀ x y, P.f x y ^ 2 = (P.h x + P.c) * P.f x y + P.z y * P.f x y := fun x y => by
    rw [f_sq]; ring
  simp only [e]
  rw [L.dbl_add, L.dbl_left, L.dbl_right]
  simp only [P.row, P.col, mul_one, mul_add, sum_add_distrib, ← sum_mul, L.α1, P.sh, P.sz]
  ring

/-- the part of `∫ (z+c)²` over the labels in conflict with `x` -/
def Q (x : X) : ℝ := ∑ y, L.β y * L.B x y * (P.z y + P.c) ^ 2

lemma Q0 (x : X) : 0 ≤ P.Q x :=
  sum_nonneg fun y _ => mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x y)) (sq_nonneg _)

lemma Q_le (x : X) : P.Q x ≤ 2 * (P.h x * (1 - L.u x)) := by
  rw [P.eh x, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 := mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x y)) (add_nonneg (P.z0 y) P.c0)
  have h2 := P.b_le y
  nlinarith

lemma rowsq (x : X) : ∑ y, L.β y * P.f x y ^ 2
    = 2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x + ∑ y, L.β y * (P.z y + P.c) ^ 2 := by
  have r : ∑ y, L.β y * (1 - L.B x y) * (P.z y + P.c) = 1 - P.h x * (1 - L.u x) := by
    have h := P.sumCz x
    have e : ∀ y, L.β y * (1 - L.B x y) * (P.z y + P.c)
        = L.β y * (1 - L.B x y) * P.z y + P.c * (L.β y * (1 - L.B x y)) := fun y => by ring
    simp only [e, sum_add_distrib, ← mul_sum, L.sumC, h]; ring
  have e : ∀ y, L.β y * P.f x y ^ 2 = P.h x ^ 2 * (L.β y * (1 - L.B x y))
      + 2 * P.h x * (L.β y * (1 - L.B x y) * (P.z y + P.c))
      - L.β y * L.B x y * (P.z y + P.c) ^ 2 + L.β y * (P.z y + P.c) ^ 2 := fun y => by
    rw [f_sq']; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, L.sumC, r]
  unfold Q; ring

/-- the charge of one label in the mean estimate -/
def charge (W : X → ℝ) (x : X) : ℝ :=
  (W x - 1) * (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)
    + P.h x * (max (1 - W x) 0 + max (W x - 1) 0 / 3) * (1 - (P.h x + P.c) * (1 - L.u x))
    + max (W x - 1) 0 * (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x)

lemma charge_le {W : X → ℝ} (W0 : ∀ x, 0 ≤ W x) (W1 : ∀ x, W x * (3 + 2 * L.u x) ≤ 4) (x : X) :
    P.charge W x ≤ P.h x * (1 - 2 * L.u x) := by
  have hu := L.u_le x
  have hu0 := L.u0 x
  have hh := P.h0 x
  have hc := P.c0
  have hc1 := P.c1
  have hQ := P.Q_le x
  have hQ0 := P.Q0 x
  have hW := W0 x
  have hW1 := W1 x
  unfold charge
  rcases le_total (W x) 1 with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    have k1 : -(2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)
        + P.h x * (1 - (P.h x + P.c) * (1 - L.u x)) ≤ P.h x * (1 - 2 * L.u x) := by
      nlinarith [mul_nonneg (mul_nonneg hh hc) (show 0 ≤ 1 - L.u x by linarith)]
    have k2 : 0 ≤ P.h x * (1 - 2 * L.u x) := mul_nonneg hh (by linarith)
    have k3 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 - W x by linarith)
    have k4 := mul_nonneg hW k2
    calc _ = (1 - W x) * (-(2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)
        + P.h x * (1 - (P.h x + P.c) * (1 - L.u x))) := by ring
      _ ≤ (1 - W x) * (P.h x * (1 - 2 * L.u x)) := k3
      _ ≤ _ := by linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    have k1 : (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)
        + P.h x / 3 * (1 - (P.h x + P.c) * (1 - L.u x))
        + (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x) ≤ P.h x * (3 + 2 * L.u x) := by
      have j1 := mul_nonneg (mul_nonneg hh (add_nonneg hh hc)) (show 0 ≤ 1 - L.u x by linarith)
      have j2 := mul_nonneg (mul_nonneg hh hh) (show 0 ≤ 1 - 2 * L.u x by linarith)
      have j3 := mul_nonneg (mul_nonneg hh hu0) (show 0 ≤ 1 - P.c by linarith)
      nlinarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ W x - 1 by linarith)
    have k3 : (W x - 1) * (P.h x * (3 + 2 * L.u x)) ≤ P.h x * (1 - 2 * L.u x) := by
      nlinarith [mul_nonneg hh (sub_nonneg.2 hW1)]
    calc _ = (W x - 1) * ((2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)
        + P.h x / 3 * (1 - (P.h x + P.c) * (1 - L.u x))
        + (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x)) := by ring
      _ ≤ _ := k2
      _ ≤ _ := k3

lemma two_mul_le {l m : ℝ} (l0 : -1 ≤ l) (l1 : l ≤ 1 / 3) (m0 : -1 ≤ m) (m1 : m ≤ 1 / 3) :
    2 * (l * m) ≤ max (-l) 0 + max l 0 / 3 + (max (-m) 0 + max m 0 / 3) ∧
    -(l * m) ≤ max l 0 + max m 0 := by
  rcases le_total l 0 with h | h <;> rcases le_total m 0 with h' | h'
  · rw [max_eq_left (by linarith : 0 ≤ -l), max_eq_right h, max_eq_left (by linarith : 0 ≤ -m),
      max_eq_right h']
    constructor <;> nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ -l), max_eq_right h, max_eq_right (by linarith : -m ≤ 0),
      max_eq_left h']
    constructor <;> nlinarith
  · rw [max_eq_right (by linarith : -l ≤ 0), max_eq_left h, max_eq_left (by linarith : 0 ≤ -m),
      max_eq_right h']
    constructor <;> nlinarith
  · rw [max_eq_right (by linarith : -l ≤ 0), max_eq_left h, max_eq_right (by linarith : -m ≤ 0),
      max_eq_left h']
    constructor <;> nlinarith

lemma mixed {l m : ℝ} (l0 : -1 ≤ l) (l1 : l ≤ 1 / 3) (m0 : -1 ≤ m) (m1 : m ≤ 1 / 3)
    (x : X) (y : Y) :
    (P.f x y ^ 2 - (P.h x + P.c) ^ 2 - (P.z y + P.c) ^ 2 + P.c ^ 2) * (l * m)
      ≤ (max (-l) 0 + max l 0 / 3) * P.h x * ((1 - L.B x y) * P.z y)
        + max l 0 * (L.B x y * ((P.h x + P.c) ^ 2 - P.c ^ 2 + (P.z y + P.c) ^ 2))
        + ((max (-m) 0 + max m 0 / 3) * P.z y * ((1 - L.B x y) * P.h x)
        + max m 0 * (L.B x y * ((P.z y + P.c) ^ 2 - P.c ^ 2 + (P.h x + P.c) ^ 2))) := by
  obtain ⟨h1, h2⟩ := two_mul_le l0 l1 m0 m1
  have hh := P.h0 x
  have hz := P.z0 y
  have hc := P.c0
  by_cases hC : L.C x y
  · have : L.B x y = 1 := ite_eq_left hC
    rw [P.f_conflict hC, this]
    have k : 0 ≤ (P.h x + P.c) ^ 2 + (P.z y + P.c) ^ 2 - P.c ^ 2 := by
      nlinarith [mul_nonneg hh hc, mul_nonneg hz hc, sq_nonneg (P.h x), sq_nonneg (P.z y),
        sq_nonneg P.c]
    have := mul_le_mul_of_nonneg_left h2 k
    calc _ = ((P.h x + P.c) ^ 2 + (P.z y + P.c) ^ 2 - P.c ^ 2) * -(l * m) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have : L.B x y = 0 := ite_eq_right hC
    rw [P.f_free hC, this]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hh hz)
    calc _ = P.h x * P.z y * (2 * (l * m)) := by ring
      _ ≤ _ := this
      _ = _ := by ring

lemma side_sum (W : X → ℝ) (x : X) :
    ∑ y, L.β y * ((max (-(W x - 1)) 0 + max (W x - 1) 0 / 3) * P.h x * ((1 - L.B x y) * P.z y)
      + max (W x - 1) 0 * (L.B x y * ((P.h x + P.c) ^ 2 - P.c ^ 2 + (P.z y + P.c) ^ 2)))
    = P.h x * (max (1 - W x) 0 + max (W x - 1) 0 / 3) * (1 - (P.h x + P.c) * (1 - L.u x))
      + max (W x - 1) 0 * (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x) := by
  have e0 : -(W x - 1) = 1 - W x := by ring
  rw [e0]
  have e : ∀ y, L.β y * ((max (1 - W x) 0 + max (W x - 1) 0 / 3) * P.h x
        * ((1 - L.B x y) * P.z y)
      + max (W x - 1) 0 * (L.B x y * ((P.h x + P.c) ^ 2 - P.c ^ 2 + (P.z y + P.c) ^ 2)))
      = (P.h x * (max (1 - W x) 0 + max (W x - 1) 0 / 3)) * (L.β y * (1 - L.B x y) * P.z y)
        + (max (W x - 1) 0 * ((P.h x + P.c) ^ 2 - P.c ^ 2)) * (L.β y * L.B x y)
        + max (W x - 1) 0 * (L.β y * L.B x y * (P.z y + P.c) ^ 2) := fun y => by ring
  simp only [e, sum_add_distrib, ← mul_sum, P.sumCz]
  change _ + _ * L.u x + _ * P.Q x = _
  ring

lemma mean_A_one {W : X → ℝ} {Z : Y → ℝ} (W0 : ∀ x, 0 ≤ W x) (Z0 : ∀ y, 0 ≤ Z y)
    (W1 : ∀ x, W x * (3 + 2 * L.u x) ≤ 4) (Z1 : ∀ y, Z y * (3 + 2 * L.v y) ≤ 4)
    (Wm : ∑ x, L.α x * W x = 1) (Zm : ∑ y, L.β y * Z y = 1) :
    L.dbl (fun x y => P.f x y ^ 2 * (W x * Z y)) ≤ 2 := by
  have l1 : ∀ x, W x - 1 ≤ 1 / 3 := fun x => by nlinarith [W1 x, W0 x, L.u0 x]
  have m1 : ∀ y, Z y - 1 ≤ 1 / 3 := fun y => by nlinarith [Z1 y, Z0 y, L.v0 y]
  have WL : ∑ x, L.α x * (W x - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, Wm, L.α1]; ring
  have ZM : ∑ y, L.β y * (Z y - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, Zm, L.β1]; ring
  -- split the double mean
  have s0 : L.dbl (fun x y => P.f x y ^ 2 * (W x * Z y))
      = L.dbl (fun x y => P.f x y ^ 2) + L.dbl (fun x y => (W x - 1) * P.f x y ^ 2)
        + L.dbl (fun x y => (Z y - 1) * P.f x y ^ 2)
        + L.dbl (fun x y => (P.f x y ^ 2 - (P.h x + P.c) ^ 2 - (P.z y + P.c) ^ 2 + P.c ^ 2)
            * ((W x - 1) * (Z y - 1)))
        + L.dbl (fun x y => (((P.h x + P.c) ^ 2 - P.c ^ 2) * (W x - 1)) * (Z y - 1))
        + L.dbl (fun x y => (W x - 1) * ((P.z y + P.c) ^ 2 * (Z y - 1))) := by
    simp only [← L.dbl_add]
    congr 1; funext x y; ring
  have s1 : L.dbl (fun x y => (((P.h x + P.c) ^ 2 - P.c ^ 2) * (W x - 1)) * (Z y - 1)) = 0 := by
    rw [L.dbl_prod (fun x => ((P.h x + P.c) ^ 2 - P.c ^ 2) * (W x - 1)) (fun y => Z y - 1), ZM,
      mul_zero]
  have s2 : L.dbl (fun x y => (W x - 1) * ((P.z y + P.c) ^ 2 * (Z y - 1))) = 0 := by
    rw [L.dbl_prod (fun x => W x - 1) (fun y => (P.z y + P.c) ^ 2 * (Z y - 1)), WL, zero_mul]
  have s3 : L.dbl (fun x y => (W x - 1) * P.f x y ^ 2)
      = ∑ x, L.α x * ((W x - 1) * (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x)) := by
    rw [L.dbl_left]
    simp only [P.rowsq]
    have e : ∀ x, L.α x * ((W x - 1) * (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x
          + ∑ y, L.β y * (P.z y + P.c) ^ 2))
        = L.α x * ((W x - 1) * (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x))
          + L.α x * (W x - 1) * ∑ y, L.β y * (P.z y + P.c) ^ 2 := fun x => by ring
    simp only [e, sum_add_distrib]
    rw [← sum_mul, WL, zero_mul, add_zero]
  have s4 : L.dbl (fun x y => (Z y - 1) * P.f x y ^ 2)
      = ∑ y, L.β y * ((Z y - 1) * (2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y)) := by
    rw [L.dbl_right]
    have r : ∀ y, ∑ x, L.α x * P.f x y ^ 2 = 2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y
        + ∑ x, L.α x * (P.h x + P.c) ^ 2 := fun y => by
      have h := P.swap.rowsq y
      simp only [f_swap] at h
      exact h
    simp only [r]
    have e : ∀ y, L.β y * ((Z y - 1) * (2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y
          + ∑ x, L.α x * (P.h x + P.c) ^ 2))
        = L.β y * ((Z y - 1) * (2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y))
          + L.β y * (Z y - 1) * ∑ x, L.α x * (P.h x + P.c) ^ 2 := fun x => by ring
    simp only [e, sum_add_distrib]
    rw [← sum_mul, ZM, zero_mul, add_zero]
  have s5 := L.dbl_mono fun x y => P.mixed (by linarith [W0 x]) (l1 x) (by linarith [Z0 y])
    (m1 y) x y
  rw [L.dbl_add] at s5
  have s6 : L.dbl (fun x y => (max (-(W x - 1)) 0 + max (W x - 1) 0 / 3) * P.h x
        * ((1 - L.B x y) * P.z y)
      + max (W x - 1) 0 * (L.B x y * ((P.h x + P.c) ^ 2 - P.c ^ 2 + (P.z y + P.c) ^ 2)))
      = ∑ x, L.α x * (P.h x * (max (1 - W x) 0 + max (W x - 1) 0 / 3)
          * (1 - (P.h x + P.c) * (1 - L.u x))
        + max (W x - 1) 0 * (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [← P.side_sum W x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have s7 : L.dbl (fun x y => (max (-(Z y - 1)) 0 + max (Z y - 1) 0 / 3) * P.z y
        * ((1 - L.B x y) * P.h x)
      + max (Z y - 1) 0 * (L.B x y * ((P.z y + P.c) ^ 2 - P.c ^ 2 + (P.h x + P.c) ^ 2)))
      = ∑ y, L.β y * (P.z y * (max (1 - Z y) 0 + max (Z y - 1) 0 / 3)
          * (1 - (P.z y + P.c) * (1 - L.v y))
        + max (Z y - 1) 0 * (((P.z y + P.c) ^ 2 - P.c ^ 2) * L.v y + P.swap.Q y)) := by
    unfold dbl
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have h := P.swap.side_sum Z y
    refine Eq.trans ?_ (congrArg (L.β y * ·) h)
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e : ∀ a b g : ℝ, a * b * g = b * (a * g) := fun a b g => by ring
    exact e _ _ _
  have c1 := sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (P.charge_le W0 W1 x) (L.α0 x)
  have c2 : ∑ y, L.β y * P.swap.charge Z y ≤ ∑ y, L.β y * (P.z y * (1 - 2 * L.v y)) :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (P.swap.charge_le Z0 Z1 y) (L.β0 y)
  have d1 : ∑ x, L.α x * P.charge W x
      = ∑ x, L.α x * ((W x - 1) * (2 * P.h x - P.h x ^ 2 * (1 - L.u x) - P.Q x))
        + ∑ x, L.α x * (P.h x * (max (1 - W x) 0 + max (W x - 1) 0 / 3)
          * (1 - (P.h x + P.c) * (1 - L.u x))
        + max (W x - 1) 0 * (((P.h x + P.c) ^ 2 - P.c ^ 2) * L.u x + P.Q x)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold charge; ring
  have d2 : ∑ y, L.β y * P.swap.charge Z y
      = ∑ y, L.β y * ((Z y - 1) * (2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y))
        + ∑ y, L.β y * (P.z y * (max (1 - Z y) 0 + max (Z y - 1) 0 / 3)
          * (1 - (P.z y + P.c) * (1 - L.v y))
        + max (Z y - 1) 0 * (((P.z y + P.c) ^ 2 - P.c ^ 2) * L.v y + P.swap.Q y)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    change L.β y * ((Z y - 1) * (2 * P.z y - P.z y ^ 2 * (1 - L.v y) - P.swap.Q y)
      + P.z y * (max (1 - Z y) 0 + max (Z y - 1) 0 / 3) * (1 - (P.z y + P.c) * (1 - L.v y))
      + max (Z y - 1) 0 * (((P.z y + P.c) ^ 2 - P.c ^ 2) * L.v y + P.swap.Q y)) = _
    ring
  have bal := P.balance
  have hU := L.mean_u_le
  have hc := P.c0
  have : 2 * P.c * ∑ x, L.α x * L.u x ≤ P.c := by nlinarith
  rw [s0, s1, s2, s3, s4, P.sumsq]
  rw [s6, s7] at s5
  rw [d1] at c1
  rw [d2] at c2
  linarith

/-- **Two-sided mean estimate.** -/
theorem mean_A {W : X → ℝ} {Z : Y → ℝ} (W0 : ∀ x, 0 ≤ W x) (Z0 : ∀ y, 0 ≤ Z y)
    (W1 : ∀ x, W x * (3 + 2 * L.u x) ≤ 4) (Z1 : ∀ y, Z y * (3 + 2 * L.v y) ≤ 4)
    (Wm : ∑ x, L.α x * W x ≤ 1) (Zm : ∑ y, L.β y * Z y ≤ 1) :
    L.dbl (fun x y => P.f x y ^ 2 * (W x * Z y)) ≤ 2 := by
  obtain ⟨W', a1, a2, a3⟩ := L.raise_cap W1 Wm
  obtain ⟨Z', b1, b2, b3⟩ := L.swap.raise_cap (W := Z) Z1 Zm
  have W0' : ∀ x, 0 ≤ W' x := fun x => (W0 x).trans (a1 x)
  have Z0' : ∀ y, 0 ≤ Z' y := fun y => (Z0 y).trans (b1 y)
  refine le_trans (L.dbl_mono fun x y => ?_) (P.mean_A_one W0' Z0' a2 b2 a3 b3)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (a1 x) (b1 y) (Z0 y) (W0' x)) (sq_nonneg _)

end Pot
end Link
end
end Thick
