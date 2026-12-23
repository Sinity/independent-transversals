module

public import ClearSets.ManyClear.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients of the product

`log_coeff_ge`: a lower bound for a coefficient of `∏ i, (1 + c i * z)` with `1 / 2 ≤ c i ≤ 1` by
the sum of the values `c i`. The values are raised from `1 / 2` to `c i` one after the other.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I] {c : I → ℝ} {s : Finset I} {i : I}

lemma coeff_lin_mul (r : ℝ) (f : ℝ[X]) (k : ℕ) :
    (lin r * f).coeff (k + 1) = f.coeff (k + 1) + r * f.coeff k := by
  rw [lin, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

lemma coeff_lin_mul_zero (r : ℝ) (f : ℝ[X]) : (lin r * f).coeff 0 = f.coeff 0 := by
  rw [lin, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero,
    add_zero]

lemma coeff_a_pow (n m : ℕ) : (a ^ n).coeff m = (n.choose m : ℝ) / 2 ^ m := by
  have ha : a = (1 + X : ℝ[X]).comp (C (1 / 2) * X) := by simp [a, b]
  rw [ha, ← pow_comp, comp_C_mul_X_coeff, coeff_one_add_X_pow, one_div_pow, mul_one_div]

lemma coeff_pos (hc : ∀ i ∈ s, 0 < c i) {k : ℕ} (hk : k ≤ #s) :
    0 < (∏ i ∈ s, lin (c i)).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [card_empty, Nat.le_zero] at hk
    simp [hk]
  | insert i s hi ih =>
    have ih {k : ℕ} := ih (k := k) fun j hj ↦ hc j (mem_insert_of_mem hj)
    have h0 : Nonneg (∏ i ∈ s, lin (c i)) :=
      nonneg_prod fun j hj ↦ nonneg_lin (hc j (mem_insert_of_mem hj)).le
    rw [card_insert_of_notMem hi] at hk
    rw [prod_insert hi]
    rcases k with _ | k
    · rw [coeff_lin_mul_zero]
      exact ih (Nat.zero_le _)
    · rw [coeff_lin_mul]
      exact add_pos_of_nonneg_of_pos (h0 _)
        (mul_pos (hc i (mem_insert_self i s)) (ih (Nat.le_of_succ_le_succ hk)))

/-- Two consecutive coefficients. -/
lemma succ_mul_coeff_le (hc : ∀ i ∈ s, 0 ≤ c i) (k : ℕ) :
    (k + 1) * (∏ i ∈ s, lin (c i)).coeff (k + 1) ≤
      (∑ i ∈ s, c i) * (∏ i ∈ s, lin (c i)).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    have ih (k : ℕ) := ih (fun j hj ↦ hc j (mem_insert_of_mem hj)) k
    have h0 : Nonneg (∏ i ∈ s, lin (c i)) :=
      nonneg_prod fun j hj ↦ nonneg_lin (hc j (mem_insert_of_mem hj))
    have hi0 := hc i (mem_insert_self i s)
    rw [prod_insert hi, sum_insert hi, coeff_lin_mul]
    have h1 := ih k
    rcases k with _ | k
    · rw [coeff_lin_mul_zero]
      push_cast at h1 ⊢
      linarith
    · have h2 := mul_le_mul_of_nonneg_left (ih k) hi0
      have h3 := mul_nonneg (mul_nonneg hi0 hi0) (h0 k)
      rw [coeff_lin_mul]
      push_cast at h1 ⊢
      linarith

/-- One value is raised. -/
lemma log_coeff_raise {k : ℕ} {q d D g A n : ℝ} (hA : 0 ≤ A) (g0 : 0 < g) (q0 : 0 < q) (q1 : q ≤ 1)
    (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (hn : 0 < n) (hD : n / 2 ≤ D) (h : (k + 1) * A ≤ (D - q) * g)
    (he : 3 * ((k + 1) / n) ≤ 1) :
    (1 - 3 * ((k + 1) / n)) * (k + 1) * (Real.log (D + d) - Real.log D) ≤
      Real.log (A + (q + d) * g) - Real.log (A + q * g) := by
  have D0 : 0 < D := by linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have E0 : 0 < A + q * g := add_pos_of_nonneg_of_pos hA (mul_pos q0 g0)
  have E1 : 0 < A + (q + d) * g := add_pos_of_nonneg_of_pos hA (mul_pos (by linarith) g0)
  set e := (k + 1) / n with hedef
  have e0 : 0 ≤ e := by positivity
  have en : e * n = k + 1 := div_mul_cancel₀ _ hn.ne'
  have l1 : Real.log (D + d) - Real.log D ≤ d / D := by
    rw [← Real.log_div (by linarith) D0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) D0)).trans_eq ?_
    rw [div_sub_one D0.ne', add_sub_cancel_left]
  have l2 : d * g / (A + (q + d) * g) ≤ Real.log (A + (q + d) * g) - Real.log (A + q * g) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos E0 E1)
    rw [Real.log_div E0.ne' E1.ne', div_sub_one E1.ne'] at h1
    have h2 : (A + q * g - (A + (q + d) * g)) / (A + (q + d) * g) =
        -(d * g / (A + (q + d) * g)) := by
      rw [← neg_div]
      ring
    linarith
  refine (mul_le_mul_of_nonneg_left l1 (mul_nonneg (by linarith) (by linarith))).trans
    (le_trans ?_ l2)
  rw [mul_div_assoc', div_le_div_iff₀ D0 E1]
  have h1 : (k + 1) * (A + (q + d) * g) ≤ (D + 3 / 2 * (k + 1)) * g := by
    have h2 : k * q * g ≤ k * 1 * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 k0) g0.le
    have h3 : (k + 1) * d * g ≤ (k + 1) * (1 / 2) * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d1 (by linarith)) g0.le
    linarith
  have h2 : (1 - 3 * e) * (D + 3 / 2 * (k + 1)) ≤ D := by
    have h3 := mul_le_mul_of_nonneg_left hD e0
    have h4 : 0 ≤ e * (k + 1) := by positivity
    linarith
  calc (1 - 3 * e) * (k + 1) * d * (A + (q + d) * g) =
        (1 - 3 * e) * d * ((k + 1) * (A + (q + d) * g)) := by ring
    _ ≤ (1 - 3 * e) * d * ((D + 3 / 2 * (k + 1)) * g) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) d0)
    _ = (1 - 3 * e) * (D + 3 / 2 * (k + 1)) * (d * g) := by ring
    _ ≤ D * (d * g) := mul_le_mul_of_nonneg_right h2 (mul_nonneg d0 g0.le)
    _ = _ := by ring

/-- **The coefficients of the product.** -/
theorem log_coeff_ge [Fintype I] (h0 : ∀ i, 1 / 2 ≤ c i) (h1 : ∀ i, c i ≤ 1) {m : ℕ} (m0 : 0 < m)
    (hm : 3 * m ≤ Fintype.card I) :
    (1 - 3 * ((m : ℝ) / Fintype.card I)) * m *
        (Real.log (∑ i, c i) - Real.log (Fintype.card I / 2)) ≤
      Real.log ((∏ i, lin (c i)).coeff m) - Real.log ((a ^ Fintype.card I).coeff m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have n0 : (0 : ℝ) < Fintype.card I := by
    have : 0 < Fintype.card I := by omega
    exact_mod_cast this
  have key (t : Finset I) :
      (1 - 3 * (((k + 1 : ℕ) : ℝ) / Fintype.card I)) * (k + 1 : ℕ) *
        (Real.log (∑ i, if i ∈ t then c i else 1 / 2) - Real.log (Fintype.card I / 2)) ≤
      Real.log ((∏ i, lin (if i ∈ t then c i else 1 / 2)).coeff (k + 1)) -
        Real.log ((a ^ Fintype.card I).coeff (k + 1)) := by
    induction t using Finset.induction_on with
    | empty =>
      have e : lin (1 / 2) = a := rfl
      simp only [notMem_empty, ite_false, sum_const, prod_const, card_univ, nsmul_eq_mul, e]
      rw [mul_one_div, sub_self, sub_self, mul_zero]
    | insert i t hi ih =>
      let f (j : I) : ℝ := if j ∈ t then c j else 1 / 2
      have f0 (j : I) : 1 / 2 ≤ f j := by
        simp only [f]
        split_ifs
        exacts [h0 j, le_rfl]
      have fi : f i = 1 / 2 := ite_eq_right hi
      have e (j : I) (hj : j ∈ univ.erase i) : (if j ∈ insert i t then c j else 1 / 2) = f j :=
        if_congr (by simp [ne_of_mem_erase hj]) rfl rfl
      have hsum : ∑ j, f j = 1 / 2 + ∑ j ∈ univ.erase i, f j := by
        rw [← add_sum_erase _ _ (mem_univ i), fi]
      have hprod : ∏ j, lin (f j) = lin (1 / 2) * ∏ j ∈ univ.erase i, lin (f j) := by
        rw [← mul_prod_erase _ _ (mem_univ i), fi]
      have hD : (Fintype.card I : ℝ) / 2 ≤ ∑ j, f j := by
        have := card_nsmul_le_sum univ f _ fun j _ ↦ f0 j
        rw [card_univ, nsmul_eq_mul] at this
        linarith
      have hN : Nonneg (∏ j ∈ univ.erase i, lin (f j)) :=
        nonneg_prod fun j _ ↦ nonneg_lin (by linarith [f0 j])
      have hcard := card_erase_add_one (mem_univ i)
      rw [card_univ] at hcard
      have h3 := log_coeff_raise (k := k) (q := 1 / 2) (d := c i - 1 / 2) (D := ∑ j, f j)
        (n := Fintype.card I)
        (hN (k + 1))
        (coeff_pos (s := univ.erase i) (c := f) (k := k) (fun j _ ↦ by linarith [f0 j]) (by omega))
        (by norm_num) (by norm_num) (by linarith [h0 i]) (by linarith [h1 i]) n0 hD (by
          rw [hsum, add_sub_cancel_left]
          exact succ_mul_coeff_le (fun j _ ↦ by linarith [f0 j]) k) (by
          rw [mul_div_assoc', div_le_one n0]
          exact_mod_cast hm)
      have e1 : ∑ j, (if j ∈ insert i t then c j else 1 / 2) = ∑ j, f j + (c i - 1 / 2) := by
        rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl e, ite_eq_left (mem_insert_self i t),
          hsum]
        ring
      have e2 : ∏ j, lin (if j ∈ insert i t then c j else 1 / 2) =
          lin (c i) * ∏ j ∈ univ.erase i, lin (f j) := by
        rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left (mem_insert_self i t),
          prod_congr rfl fun j hj ↦ congrArg lin (e j hj)]
      rw [add_sub_cancel] at h3
      rw [← coeff_lin_mul, ← coeff_lin_mul, ← hprod] at h3
      rw [e1, e2]
      push_cast at ih h3 ⊢
      linarith
  have h2 := key univ
  simpa only [mem_univ, ite_true] using h2

end ClearRows.Links
