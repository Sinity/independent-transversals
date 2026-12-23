module

public import ClearRows.Links.Sieve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An average load of at most one quarter

`SmallSums p s` says that the numbers `p i j` are nonnegative and have the sum at most `1 / 4` in
every row of `s`. Then `mu p s` is at least `w * a ^ (n - 1)` for `n` rows, coefficient by
coefficient.

* `SmallSums.bound`: this bound.
* `coeff_bound`: the coefficients of the bound.
* `choose_le_of_smallSums`: the bound for the mean of the binomial coefficients.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I]

/-- The condition for the numbers of the pairs. -/
structure SmallSums (p : I → I → ℝ) (s : Finset I) : Prop where
  symm : ∀ i j, p i j = p j i
  nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ p i j
  sum_le : ∀ i ∈ s, ∑ j ∈ s.erase i, p i j ≤ 1 / 4

variable {p : I → I → ℝ} {s : Finset I}

lemma SmallSums.erase (h : SmallSums p s) (i : I) : SmallSums p (s.erase i) := by
  refine ⟨h.symm, fun j hj k hk ↦ h.nonneg j (mem_of_mem_erase hj) k (mem_of_mem_erase hk),
    fun j hj ↦ ?_⟩
  have hj' := mem_of_mem_erase hj
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase j (erase_subset i s)) fun k hk _ ↦
    h.nonneg j hj' k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm).trans (h.sum_le j hj')

/-- One row changes the polynomial by the factor `a` at least. -/
lemma SmallSums.step (h : SmallSums p s) :
    Nonneg (mu p s) ∧ ∀ i ∈ s, Nonneg (mu p s - a * mu p (s.erase i)) := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    have key (i : I) (hi : i ∈ s) : Nonneg (mu p s - a * mu p (s.erase i)) := by
      obtain ⟨h1, h2⟩ := ih _ (card_erase_lt_of_mem hi) (h.erase i) rfl
      have e : mu p s - a * mu p (s.erase i) =
          b * (C (1 - 4 * ∑ j ∈ s.erase i, p i j) * mu p (s.erase i) + ∑ j ∈ s.erase i,
            C (4 * p i j) * (mu p (s.erase i) - a * mu p ((s.erase i).erase j))) := by
        simp only [mu_eq h.symm hi, expand, mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum,
          ← mul_sum, C_sub, C_1, C_mul, mul_assoc]
        have e2 : ∑ j ∈ s.erase i, C (p i j) * (a * mu p ((s.erase i).erase j)) =
            a * ∑ j ∈ s.erase i, C (p i j) * mu p ((s.erase i).erase j) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
        rw [e2, u, w, show (C 4 : ℝ[X]) = 4 from rfl]
        ring
      rw [e]
      refine nonneg_b.mul (((Nonneg.C ?_).mul h1).add (.sum fun j hj ↦ (Nonneg.C ?_).mul (h2 j hj)))
      · linarith [h.sum_le i hi]
      · have := h.nonneg i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
        positivity
    refine ⟨?_, key⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [mu_empty]
      exact .one
    · simpa using (key i hi).add (nonneg_a.mul (ih _ (card_erase_lt_of_mem hi) (h.erase i) rfl).1)

/-- **The bound for the matching polynomial.** -/
theorem SmallSums.bound (h : SmallSums p s) {n : ℕ} (hn : #s = n + 1) :
    Nonneg (mu p s - w * a ^ n) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp hn
    have e : mu p {i} = w := by
      rw [mu_eq h.symm (mem_singleton_self i), expand]
      simp [mu_empty]
    simpa [e] using Nonneg.zero
  | succ n ih =>
    obtain ⟨i, hi⟩ : s.Nonempty := card_pos.mp (by omega)
    have h1 := (h.step.2 i hi).add
      (nonneg_a.mul (ih (h.erase i) (by rw [card_erase_of_mem hi, hn, Nat.add_sub_cancel])))
    rwa [show mu p s - a * mu p (s.erase i) + a * (mu p (s.erase i) - w * a ^ n) =
      mu p s - w * a ^ (n + 1) by ring] at h1

/-- The coefficients of the bound. -/
lemma coeff_bound (n m : ℕ) : (w * a ^ n).coeff m =
    (1 + m / (n + 1 : ℕ)) * ((n + 1).choose m / 2 ^ m : ℝ) := by
  have ha : a ^ n = ((1 + X : ℝ[X]) ^ n).comp (C (1 / 2) * X) := by simp [a, b]
  have h0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [w_eq, add_mul, one_mul, coeff_add]
  obtain _ | m := m
  · simp [coeff_zero_eq_eval_zero, a, b]
  · have h1 : ((n + 1 : ℕ) : ℝ) * n.choose m = (n + 1).choose (m + 1) * (m + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    have h2 : ((n + 1).choose (m + 1) : ℝ) = n.choose m + n.choose (m + 1) := by
      exact_mod_cast Nat.choose_succ_succ n m
    rw [coeff_X_mul, ha, comp_C_mul_X_coeff, comp_C_mul_X_coeff, coeff_one_add_X_pow,
      coeff_one_add_X_pow, one_div_pow, one_div_pow]
    field_simp
    rw [pow_succ]
    linear_combination (2 : ℝ) ^ m * (h1 - ((n + 1 : ℕ) : ℝ) * h2)

/-- The sums over matchings are positive. -/
lemma SmallSums.top_pos [Fintype I] (h : SmallSums p univ) (U : Finset (Sym2 I)) :
    0 < top (cut p U) univ := by
  have h2 : SmallSums (cut p U) univ := by
    refine ⟨cut_symm h.symm U, fun i hi j hj hij ↦ ?_, fun i hi ↦
      (sum_le_sum fun j hj ↦ ?_).trans (h.sum_le i hi)⟩
    · unfold cut
      split_ifs
      exacts [h.nonneg i hi j hj hij, le_rfl]
    · unfold cut
      split_ifs
      exacts [le_rfl, h.nonneg i hi j (mem_univ j) (ne_of_mem_erase hj).symm]
  rcases hn : #(univ : Finset I) with _ | n
  · rw [card_eq_zero.mp hn, top_empty]
    exact one_pos
  · have h3 := h2.bound hn (n + 1)
    rw [coeff_sub, ← hn, ← top, sub_nonneg, hn, coeff_bound, Nat.choose_self] at h3
    exact lt_of_lt_of_le (by positivity) h3

/-- **The bound for the mean of the binomial coefficients.** -/
theorem choose_le_of_smallSums [Fintype I] [Nonempty I] {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : I → V → ℝ} (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (h : SmallSums (link G P) univ) (m : ℕ) :
    (1 + m / Fintype.card I) * ((Fintype.card I).choose m / 2 ^ m : ℝ) ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  have h2 := h.bound hn m
  rw [coeff_sub, sub_nonneg, coeff_bound, ← Nat.succ_eq_add_one, ← hn] at h2
  exact h2.trans (coeff_mu_le_mean h0 h1 h.top_pos m)

end ClearRows.Links
