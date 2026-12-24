module

public import FreeLabel.Variance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Counting the blocked mass

A chosen label blocks labels of mass at most `1` in the other rows. So in every choice the blocked
mass of all rows is at most the number of rows that do not take their free label. `star` is the mean
of this inequality, for all systems and all free masses. Together with a bound for the variance of
the free mass in every row it gives `sum_sub_nonneg`.
-/

@[expose] public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

/-- The blocked mass is at most the number of rows that take a label. -/
theorem sum_blocked_le (hm : ∀ v, 0 ≤ m v) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    {x : ∀ r, Option (L r)} (hx : ∀ r ∉ A, x r = none) :
    ∑ i ∈ A, ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) ≤
      ∑ i ∈ A, if x i = none then 0 else 1 := by
  have h0 : ∀ u : Σ r, L r, 0 ≤ chosen u x := fun u ↦ by
    unfold chosen
    split_ifs <;> norm_num
  have h1 : ∀ v, 1 - isFree G v x ≤ ∑ u, conflict G v u * chosen u x := fun v ↦ by
    have := repeated_nonneg (G := G) x v
    unfold isFree
    split_ifs at this ⊢ <;> linarith
  have h2 : ∀ v, 0 ≤ m v * (1 - isFree G v x) := fun v ↦ mul_nonneg (hm v) (by
    rcases isFree_eq (G := G) v x with h | h <;> norm_num [h])
  calc _ ≤ ∑ i, ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ ↦ sum_nonneg fun a _ ↦ h2 _
    _ = ∑ v, m v * (1 - isFree G v x) := by rw [Fintype.sum_sigma]
    _ ≤ ∑ v, m v * ∑ u, conflict G v u * chosen u x :=
        sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (h1 v) (hm v)
    _ = ∑ u, chosen u x * ∑ v, conflict G u v * m v := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
        rw [conflict_symm]
        ring
    _ ≤ ∑ u, chosen u x := sum_le_sum fun u _ ↦ mul_le_of_le_one_right (h0 u) (load u)
    _ = ∑ i, if x i = none then 0 else 1 := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun i _ ↦ ?_
        cases hxi : x i <;> simp [chosen, hxi]
    _ = _ := (sum_subset (subset_univ A) fun i _ hi ↦ by simp [hx i hi]).symm

omit [Fintype R] in
theorem freeMass_update (i : R) (x : ∀ r, Option (L r)) (o : Option (L i)) :
    freeMass G m i 1 (update x i o) = freeMass G m i 1 x := by
  refine sum_congr rfl fun a _ ↦ ?_
  have : Free G (update x i o) ⟨i, a⟩ ↔ Free G x ⟨i, a⟩ :=
    forall_congr' fun s ↦ forall_congr' fun hs ↦ by rw [update_of_ne hs]
  simp only [isFree, this]

theorem count_eq_add {i : R} (hi : i ∈ A) : count G m z A =
    z i * count G m z (A.erase i) + total G m z (A.erase i) (freeMass G m i 1) := by
  rw [count_eq hi, total_freeMass]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← total_free, Pi.one_apply, mul_one]
  rfl

/-- **The mean of the blocked mass**, for all systems. -/
theorem star (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (A : Finset R) :
    ∑ _i ∈ A, 2 * count G m z A ≤
      ∑ i ∈ A, (total G m z (A.erase i) (fun x ↦ freeMass G m i 1 x ^ 2) +
        (z i + 1) * total G m z (A.erase i) (freeMass G m i 1)) := by
  have h1 : ∀ i ∈ A, total G m z A (freeMass G m i 1) =
      z i * total G m z (A.erase i) (freeMass G m i 1) +
        total G m z (A.erase i) fun x ↦ freeMass G m i 1 x ^ 2 := by
    intro i hi
    rw [total_eq hi]
    simp only [freeMass_update]
    congr 1
    rw [← total_sum]
    refine total_congr fun x _ ↦ ?_
    rw [sq]
    nth_rw 2 [freeMass]
    rw [sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [isFree, Pi.one_apply]
    split_ifs <;> ring
  have h2 : ∀ i ∈ A, total G m z A (fun x ↦ if x i = none then 0 else 1) =
      total G m z (A.erase i) (freeMass G m i 1) := by
    intro i hi
    rw [total_eq hi, total_freeMass]
    simp [isFree, total]
  have h3 : ∀ (i : R) (x : ∀ r, Option (L r)),
      ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) = 2 - freeMass G m i 1 x := by
    intro i x
    rw [← mass i, freeMass, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by simp only [Pi.one_apply]; ring
  have h4 : total G m z A (fun x ↦ ∑ i ∈ A, 1 * ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x)) ≤
      total G m z A fun x ↦ ∑ i ∈ A, 1 * if x i = none then 0 else 1 := by
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : ∀ r ∉ A, x r = none
    · refine mul_le_mul_of_nonneg_left ?_ ?_
      · simpa only [one_mul] using sum_blocked_le hm load hx
      · split_ifs
        exacts [prod_factor_nonneg hm hz x, le_rfl]
    · push Not at hx
      obtain ⟨r, hr, hx⟩ := hx
      simp [prod_factor_eq_zero hr hx]
  rw [total_sum, total_sum] at h4
  have h5 : ∀ i, total G m z A (fun x ↦ ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x)) =
      2 * count G m z A - total G m z A (freeMass G m i 1) := by
    intro i
    rw [total_congr (g := fun x ↦ 2 * 1 + -1 * freeMass G m i 1 x) fun x _ ↦ by rw [h3]; ring,
      total_add, total_const_mul, total_const_mul, count]
    ring
  simp only [one_mul, h5, sum_sub_distrib] at h4
  rw [sum_congr rfl h1, sum_congr rfl h2] at h4
  simp only [add_mul, one_mul, sum_add_distrib] at h4 ⊢
  linarith

/-- **The sum over the rows**, if the variance of the free mass is small in every row. -/
theorem sum_sub_nonneg (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (A : Finset R)
    (hA : ∀ i ∈ A, Bounded G m z i (A.erase i)) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) := by
  have hZ := count_pos (G := G) hm hz A
  have h1 := star (G := G) hm (fun r ↦ (hz r).le) mass load A
  rw [← sub_nonneg, ← sum_sub_distrib] at h1
  refine le_trans (div_nonneg (mul_nonneg zero_le_two h1) hZ.le) ?_
  rw [mul_sum, sum_div]
  refine sum_le_sum fun i hi ↦ ?_
  have hC := count_pos (G := G) hm hz (A.erase i)
  have h2 := (hA i hi).sq_le hm (mass i)
  have h3 := count_eq_add (G := G) (m := m) (z := z) hi
  set C := count G m z (A.erase i)
  set Z := count G m z A
  set H := total G m z (A.erase i) (freeMass G m i 1)
  set S := total G m z (A.erase i) fun x ↦ freeMass G m i 1 x ^ 2
  have e1 : Z / C - (z i ^ 2 + 4 * z i) * (C / Z) =
      (Z ^ 2 - (z i ^ 2 + 4 * z i) * C ^ 2) / (C * Z) := by
    field_simp
  rw [e1, div_le_div_iff₀ hZ (mul_pos hC hZ)]
  have h4 : C * (2 * (S + (z i + 1) * H - 2 * Z)) ≤ Z ^ 2 - (z i ^ 2 + 4 * z i) * C ^ 2 := by
    have : Z ^ 2 - (z i ^ 2 + 4 * z i) * C ^ 2 - C * (2 * (S + (z i + 1) * H - 2 * Z)) =
        2 * (C * H + H ^ 2 / 2 - C * S) := by
      rw [h3]
      ring
    linarith
  linarith [mul_le_mul_of_nonneg_right h4 hZ.le]

end FreeLabel
