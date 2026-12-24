module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# The mean over all orders of the rows

For a row `i` and numbers `f j ≥ 0` for the other rows let `S` and `S'` be the sums of `f` over the
rows before and after `i`, and `s = S + S'`. In an order and its reverse, row `i` contributes
`log (a - S) + log (a - S') = log (a * (a - s) + S * S')`. The product `S * S'` is at most the sum
`P` of `f j * f k` over all pairs, and `P / 3` in the mean. This file follows `Orders.lean` of the
project on diffuse rows, where `a = 2`.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

variable {R : Type*} [Fintype R]

/-- Row `i` lies between `j` and `k`, in this direction, in one sixth of all orders. -/
theorem card_between {i j k : R} (hji : j ≠ i) (hik : i ≠ k) (hjk : j ≠ k) :
    6 * #{e : R ≃ Fin (Fintype.card R) | e j < e i ∧ e i < e k}
      = Fintype.card (R ≃ Fin (Fintype.card R)) := by
  let C (a b c : R) : ℕ := #{e : R ≃ Fin (Fintype.card R) | e a < e b ∧ e b < e c}
  have sym (σ : Equiv.Perm R) (a b c : R) : C (σ a) (σ b) (σ c) = C a b c :=
    card_equiv (Equiv.equivCongr σ.symm (Equiv.refl _)) fun e ↦ by simp
  have left {a b c : R} (hac : a ≠ c) (hbc : b ≠ c) : C b a c = C a b c := by
    simpa [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] using sym (Equiv.swap a b) a b c
  have right {a b c : R} (hab : a ≠ b) (hac : a ≠ c) : C a c b = C a b c := by
    simpa [Equiv.swap_apply_of_ne_of_ne hab hac] using sym (Equiv.swap b c) a b c
  have total : C j i k + C i j k + C j k i + C i k j + C k j i + C k i j
      = Fintype.card (R ≃ Fin (Fintype.card R)) := by
    simp only [C, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine (sum_congr rfl fun e _ ↦ ?_).trans (card_eq_sum_ones univ).symm
    have h1 := Fin.val_ne_of_ne (e.injective.ne hji)
    have h2 := Fin.val_ne_of_ne (e.injective.ne hik)
    have h3 := Fin.val_ne_of_ne (e.injective.ne hjk)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  have h1 : C i j k = C j i k := left hjk hik
  have h2 : C j k i = C j i k := right hji hjk
  have h3 : C i k j = C i j k := right hji.symm hik
  have h4 : C k j i = C j k i := left hji hik.symm
  have h5 : C k i j = C i k j := left hji.symm hjk.symm
  change 6 * C j i k = _
  omega

/-- The sum over all orders of the product of the sums before and after `i`. -/
theorem sum_before_mul_after {f : R → ℝ} {i : R} (hi : f i = 0) :
    ∑ e : R ≃ Fin (Fintype.card R), (∑ j with e j < e i, f j) * ∑ k with e i < e k, f k
      = Fintype.card (R ≃ Fin (Fintype.card R)) * (((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 6) := by
  set N := Fintype.card (R ≃ Fin (Fintype.card R)) with hN
  have pair (j k : R) : ∑ e : R ≃ Fin (Fintype.card R),
      (if e j < e i ∧ e i < e k then f j * f k else 0)
      = N / 6 * (f j * f k - if j = k then f j ^ 2 else 0) := by
    by_cases hji : j = i
    · simp [hji, hi]
    by_cases hik : i = k
    · simp [← hik, hi, hji]
    by_cases hjk : j = k
    · subst hjk
      have h (e : R ≃ Fin (Fintype.card R)) : ¬ (e j < e i ∧ e i < e j) := fun h ↦ h.1.not_gt h.2
      simp [sq, h]
    · have h := congrArg (Nat.cast (R := ℝ)) (card_between hji hik hjk)
      push_cast at h
      rw [← sum_filter, sum_const, nsmul_eq_mul, ite_eq_right hjk, hN, ← h]
      ring
  calc _ = ∑ e : R ≃ Fin (Fintype.card R), ∑ j, ∑ k,
        (if e j < e i ∧ e i < e k then f j * f k else 0) := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [sum_filter, sum_filter, sum_mul_sum]
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp_all
    _ = ∑ j, ∑ k, N / 6 * (f j * f k - if j = k then f j ^ 2 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ pair j k
    _ = _ := by
        simp only [← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
        rw [sq (∑ j, f j), sum_mul]
        ring

/-- The chord of the logarithm between `a` and `a + p`. -/
theorem log_add_ge {a x p : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxp : x ≤ p) :
    log a + x / p * (log (a + p) - log a) ≤ log (a + x) := by
  rcases (hx.trans hxp).eq_or_lt with rfl | hp
  · simp [le_antisymm hxp hx]
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (add_pos ha hp)) (sub_nonneg.mpr ((div_le_one hp).mpr hxp))
    (div_nonneg hx hp.le) (sub_add_cancel 1 (x / p))
  simp only [smul_eq_mul] at h
  have e : (1 - x / p) * a + x / p * (a + p) = a + x := by
    field_simp
    ring
  rw [e] at h
  linarith

/-- For numbers in `[0, 1]`, the sum of the products over all pairs is at least the sum minus
one. -/
theorem sum_sub_one_le {f : R → ℝ} (nonneg : ∀ j, 0 ≤ f j) (le_one : ∀ j, f j ≤ 1) :
    ∑ j, f j - 1 ≤ ((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 2 := by
  suffices h : ∀ A : Finset R,
      ∑ j ∈ A, f j - 1 ≤ ((∑ j ∈ A, f j) ^ 2 - ∑ j ∈ A, f j ^ 2) / 2 from h univ
  intro A
  induction A using Finset.induction_on with
  | empty => norm_num
  | insert a A ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h0 := sum_sq_le_sq_sum_of_nonneg (s := A) fun j _ ↦ nonneg j
    have h1 := nonneg a
    have h2 := le_one a
    rcases le_total (∑ j ∈ A, f j) 1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.mpr h)]

/-- The sums before and after `i`. -/
theorem split_sum {f : R → ℝ} {i : R} (hi : f i = 0) (e : R ≃ Fin (Fintype.card R)) :
    ∑ j, f j = ∑ j with e j < e i, f j + ∑ j with e i < e j, f j := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (e j) (e i) with h | h | h
  · simp [h, h.not_gt]
  · simp [e.injective h, hi]
  · simp [h, h.not_gt]

/-- The mean contribution of a row is not negative. -/
theorem sum_log_nonneg {f : R → ℝ} {i : R} {a : ℝ} (hi : f i = 0) (nonneg : ∀ j, 0 ≤ f j)
    (le_one : ∀ j, f j ≤ 1) (ha : ∑ j, f j < a)
    (small : ∑ j, f j ≤ 1 → 1 ≤ a * (a - ∑ j, f j))
    (large : 1 < ∑ j, f j → 1 ≤ (a * (a - ∑ j, f j)) ^ 2 * ((a - 1) * (a + 1 - ∑ j, f j))) :
    0 ≤ ∑ e : R ≃ Fin (Fintype.card R),
      (log (a - ∑ j with e j < e i, f j) + log (a - ∑ j with e i < e j, f j)) := by
  set s := ∑ j, f j with hs
  have hs0 : 0 ≤ s := sum_nonneg fun j _ ↦ nonneg j
  set p := (s ^ 2 - ∑ j, f j ^ 2) / 2 with hp
  set N := Fintype.card (R ≃ Fin (Fintype.card R))
  have h3 (e : R ≃ Fin (Fintype.card R)) : 0 ≤ ∑ j with e j < e i, f j :=
    sum_nonneg fun j _ ↦ nonneg j
  have h4 (e : R ≃ Fin (Fintype.card R)) : 0 ≤ ∑ j with e i < e j, f j :=
    sum_nonneg fun j _ ↦ nonneg j
  have join (e : R ≃ Fin (Fintype.card R)) :
      log (a - ∑ j with e j < e i, f j) + log (a - ∑ j with e i < e j, f j) =
        log (a * (a - s) + (∑ j with e j < e i, f j) * ∑ j with e i < e j, f j) := by
    have h := split_sum hi e
    rw [← log_mul (by linarith [h4 e]) (by linarith [h3 e])]
    congr 1
    rw [hs, h]
    ring
  simp only [join]
  rcases le_or_gt s 1 with h1 | h1
  · refine sum_nonneg fun e _ ↦ log_nonneg ?_
    linarith [small h1, mul_nonneg (h3 e) (h4 e)]
  have b0 : 0 < a * (a - s) := mul_pos (by linarith) (by linarith)
  have term (e : R ≃ Fin (Fintype.card R)) : log (a * (a - s)) +
      (∑ j with e j < e i, f j) * (∑ j with e i < e j, f j) / p *
        (log (a * (a - s) + p) - log (a * (a - s))) ≤
      log (a * (a - s) + (∑ j with e j < e i, f j) * ∑ j with e i < e j, f j) := by
    refine log_add_ge b0 (mul_nonneg (h3 e) (h4 e)) ?_
    have hq := split_sum (f := fun j ↦ f j ^ 2) (i := i) (by simp [hi]) e
    have h5 := sum_sq_le_sq_sum_of_nonneg (s := ({j | e j < e i} : Finset R)) fun j _ ↦ nonneg j
    have h6 := sum_sq_le_sq_sum_of_nonneg (s := ({j | e i < e j} : Finset R)) fun j _ ↦ nonneg j
    rw [hp, hq, hs, split_sum hi e]
    linarith
  have mean : ∑ e : R ≃ Fin (Fintype.card R),
      (∑ j with e j < e i, f j) * (∑ j with e i < e j, f j) = N * (p / 3) := by
    rw [sum_before_mul_after hi, hp]
    ring
  have h := sum_le_sum fun e (_ : e ∈ univ) ↦ term e
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← sum_div, mean] at h
  refine le_trans ?_ h
  have hP : s - 1 ≤ p := sum_sub_one_le nonneg le_one
  have p0 : 0 < p := by linarith
  have c0 : 0 < (a - 1) * (a + 1 - s) := mul_pos (by linarith) (by linarith)
  have h7 : log ((a - 1) * (a + 1 - s)) ≤ log (a * (a - s) + p) :=
    log_le_log c0 (by linarith)
  have h8 := log_nonneg (large h1)
  rw [log_mul (by positivity) c0.ne', log_pow] at h8
  push_cast at h8
  have h9 : N * log (a * (a - s)) + N * (p / 3) / p * (log (a * (a - s) + p) - log (a * (a - s)))
      = N / 3 * (2 * log (a * (a - s)) + log (a * (a - s) + p)) := by
    field_simp
    ring
  rw [h9]
  exact mul_nonneg (by positivity) (by linarith)

end WeightedClasses
