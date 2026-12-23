module

public import ClearRows.Links.Heavy
public import ClearRows.Links.Sieve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Positivity

/-!
# The bound under a condition on the pairs of rows

* `coeff_ring_le`: the bound for all coefficients.
* `coeff_ring`: the coefficients of the bound.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P : I → V → ℝ} {v : I → I → ℝ}

/-- The coefficients of the bound. -/
lemma coeff_ring {n m : ℕ} (hn : n ≠ 0) :
    (ring n).coeff m = (n.choose m : ℝ) / 2 ^ m + if m = n then 1 / 2 ^ n else 0 := by
  have ha : a = (1 + X : ℝ[X]).comp (C (1 / 2) * X) := by simp [a, b]
  have hb : b ^ n = C ((1 / 2) ^ n) * X ^ n := by rw [b, mul_pow, C_pow]
  rw [ring, ite_eq_right hn, coeff_add, ha, ← pow_comp, comp_C_mul_X_coeff, coeff_one_add_X_pow, hb,
    coeff_C_mul, coeff_X_pow, one_div_pow, one_div_pow, mul_one_div, mul_ite, mul_one, mul_zero]

/-- The sums over matchings are positive. -/
lemma top_pos {p : I → I → ℝ} (h : System p v univ) (U : Finset (Sym2 I)) :
    0 < top (cut p U) univ := by
  have le {i j : I} (hij : i ≠ j) : cut p U i j ≤ p i j := by
    unfold cut
    split_ifs
    exacts [le_rfl, h.nonneg i (mem_univ i) j (mem_univ j) hij]
  have h2 : System (cut p U) v univ := by
    refine ⟨cut_symm h.symm U, fun i hi j hj hij ↦ ?_, h.weight_nonneg,
      fun i hi j hj hij ↦ (le hij).trans (h.le_mul i hi j hj hij),
      fun i hi j hj hij ↦ (le hij).trans (h.le_half i hi j hj hij), h.sum_le⟩
    unfold cut
    split_ifs
    exacts [h.nonneg i hi j hj hij, le_rfl]
  have h3 := bound _ _ _ univ h2 (Nat.lt_succ_self _) #(univ : Finset I)
  rw [coeff_sub, ← top, sub_nonneg] at h3
  refine lt_of_lt_of_le ?_ h3
  by_cases h4 : #(univ : Finset I) = 0
  · simp [h4, ring]
  · rw [coeff_ring h4, ite_eq_left rfl, Nat.choose_self]
    positivity

/-- **The bound for all coefficients.** -/
theorem coeff_ring_le (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (h : System (link G P) v univ) (m : ℕ) : (ring (Fintype.card I)).coeff m ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) := by
  have h2 := bound _ _ _ univ h (Nat.lt_succ_self _) m
  rw [coeff_sub, sub_nonneg, card_univ] at h2
  exact h2.trans (coeff_mu_le_mean h0 h1 (top_pos h) m)

/-- **The bound for the mean of the binomial coefficients.** -/
theorem choose_le_of_system (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (h : System (link G P) v univ) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := by
  have h2 := coeff_ring_le h0 h1 h m
  rwa [coeff_ring (Nat.ne_zero_of_lt hm), ite_eq_right hm.ne, add_zero] at h2

end ClearRows.Links
