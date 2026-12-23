module

public import ClearSets.ManyClear.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

/-- One value is raised. The derivatives of the two sides are compared. -/
lemma log_coeff_raise {k : ℕ} {q d D g A n : ℝ} (hA : 0 ≤ A) (g0 : 0 < g) (q0 : 0 < q)
    (d0 : 0 ≤ d) (d1 : q + d ≤ 1) (hn : 0 < n) (hD : n / 2 ≤ D) (h : (k + 1) * A ≤ (D - q) * g) :
    (1 - 2 * ((k + 1) / n)) * (k + 1) * (Real.log (D + d) - Real.log D) ≤
      Real.log (A + (q + d) * g) - Real.log (A + q * g) := by
  have D0 : 0 < D := by linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set e := (k + 1) / n with hedef
  have e0 : 0 ≤ e := by positivity
  have en : e * n = k + 1 := div_mul_cancel₀ _ hn.ne'
  let f (t : ℝ) : ℝ := Real.log (A + (q + t) * g) - (1 - 2 * e) * (k + 1) * Real.log (D + t)
  have pos {t : ℝ} (ht : 0 ≤ t) : 0 < A + (q + t) * g :=
    add_pos_of_nonneg_of_pos hA (mul_pos (by linarith) g0)
  have hf {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt f (g / (A + (q + t) * g) - (1 - 2 * e) * (k + 1) * (1 / (D + t))) t := by
    have a1 : HasDerivAt (fun t : ℝ ↦ A + (q + t) * g) g t := by
      simpa using (((hasDerivAt_id t).const_add q).mul_const g).const_add A
    have a2 : HasDerivAt (fun t : ℝ ↦ D + t) 1 t := (hasDerivAt_id t).const_add D
    exact (a1.log (pos ht).ne').sub ((a2.log (by linarith)).const_mul _)
  have h1 : MonotoneOn f (Set.Icc 0 d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hf ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hf ht.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨t0, t1⟩ := ht
      have Dt : 0 < D + t := by linarith
      rw [(hf t0.le).deriv, sub_nonneg, mul_one_div, div_le_div_iff₀ Dt (pos t0.le)]
      have h2 : (k + 1) * (A + (q + t) * g) ≤ (D + t + k) * g := by
        have : k * (q + t) * g ≤ k * 1 * g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) k0) g0.le
        linarith
      have h3 : k ≤ 2 * e * (D + t) := by
        have := mul_le_mul_of_nonneg_left (by linarith : n / 2 ≤ D + t) e0
        linarith
      have h4 : 0 ≤ (k + 1) * (A + (q + t) * g) := mul_nonneg (by linarith) (pos t0.le).le
      rcases le_or_gt (1 - 2 * e) 0 with h5 | h5
      · have h6 := mul_nonneg_of_nonpos_of_nonpos h5 (neg_nonpos.mpr h4)
        have h7 := mul_pos g0 Dt
        linarith
      · have h6 := mul_le_mul_of_nonneg_left h2 h5.le
        have h7 := mul_le_mul_of_nonneg_right h3 g0.le
        have h8 : 0 ≤ e * k * g := by positivity
        linarith
  have h2 := h1 (Set.left_mem_Icc.mpr d0) (Set.right_mem_Icc.mpr d0) d0
  simp only [f, add_zero] at h2
  linarith

/-- **The coefficients of the product.** -/
theorem log_coeff_ge [Fintype I] (h0 : ∀ i, 1 / 2 ≤ c i) (h1 : ∀ i, c i ≤ 1) {m : ℕ} (m0 : 0 < m)
    (hm : m ≤ Fintype.card I) :
    (1 - 2 * ((m : ℝ) / Fintype.card I)) * m *
        (Real.log (∑ i, c i) - Real.log (Fintype.card I / 2)) ≤
      Real.log ((∏ i, lin (c i)).coeff m) - Real.log ((a ^ Fintype.card I).coeff m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have n0 : (0 : ℝ) < Fintype.card I := by
    have : 0 < Fintype.card I := by omega
    exact_mod_cast this
  have key (t : Finset I) :
      (1 - 2 * (((k + 1 : ℕ) : ℝ) / Fintype.card I)) * (k + 1 : ℕ) *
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
        (by norm_num) (by linarith [h0 i]) (by linarith [h1 i]) n0 hD (by
          rw [hsum, add_sub_cancel_left]
          exact succ_mul_coeff_le (fun j _ ↦ by linarith [f0 j]) k)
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
