module

public import ClearRows.Sets.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Unions of systems

The rows `I ⊕ J` fall into two parts without conflicts between them.

* `Bound.sum`: the bounds for the two parts give the bound for all rows.
-/

@[expose] public section

namespace ClearRows.Sets

open Finset

variable {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {w : I ⊕ J → V → ℝ}

/-- The numbers of clear rows in the two parts are independent. -/
lemma mean_choose_sum
    (apart : ∀ i j u v, w (.inl i) u ≠ 0 → w (.inr j) v ≠ 0 → ¬ G.Adj u v) (m : ℕ) :
    (mean w fun x ↦ ((clearRows G x).choose m : ℝ)) = ∑ a ∈ antidiagonal m,
      (mean (fun i ↦ w (.inl i)) fun x ↦ ((clearRows G x).choose a.1 : ℝ)) *
        mean (fun j ↦ w (.inr j)) fun x ↦ ((clearRows G x).choose a.2 : ℝ) := by
  have h (a : ℕ × ℕ) : (mean (fun i ↦ w (.inl i)) fun x ↦ ((clearRows G x).choose a.1 : ℝ)) *
      (mean (fun j ↦ w (.inr j)) fun x ↦ ((clearRows G x).choose a.2 : ℝ)) =
        ∑ p : (I → V) × (J → V), prob (fun i ↦ w (.inl i)) p.1 * prob (fun j ↦ w (.inr j)) p.2 *
          ((clearRows G p.1).choose a.1 * (clearRows G p.2).choose a.2) := by
    rw [mean, mean, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  simp only [h]
  rw [sum_comm, mean, ← (Equiv.sumArrowEquivProdArrow I J V).symm.sum_comp]
  refine sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  have hp : prob w ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y)) =
      prob (fun i ↦ w (.inl i)) x * prob (fun j ↦ w (.inr j)) y := by
    simp [prob, Equiv.sumArrowEquivProdArrow]
  rw [hp, ← mul_sum]
  by_cases hx : prob (fun i ↦ w (.inl i)) x = 0
  · simp [hx]
  by_cases hy : prob (fun j ↦ w (.inr j)) y = 0
  · simp [hy]
  have hxy (i : I) (j : J) : ¬ G.Adj (x i) (y j) :=
    apart i j _ _ (prod_ne_zero_iff.mp hx i (mem_univ i)) (prod_ne_zero_iff.mp hy j (mem_univ j))
  have hf : clearRows G ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y)) =
      clearRows G x + clearRows G y := by
    have hyx (j : J) (i : I) : ¬ G.Adj (y j) (x i) := fun h ↦ hxy i j h.symm
    simp only [clearRows, card_filter, Fintype.sum_sum_type, Sum.forall, hxy, hyx,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
      not_false_eq_true, implies_true, and_true, true_and]
  rw [hf, Nat.add_choose_eq]
  push_cast
  rfl

/-- **The bound passes to unions without conflicts between the parts.** -/
theorem Bound.sum (w0 : ∀ i u, 0 ≤ w i u)
    (apart : ∀ i j u v, w (.inl i) u ≠ 0 → w (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (h₁ : Bound G fun i ↦ w (.inl i)) (h₂ : Bound G fun j ↦ w (.inr j)) : Bound G w := by
  intro m
  rw [mean_choose_sum apart, Fintype.card_sum, Nat.add_choose_eq, Nat.cast_sum, sum_div]
  refine sum_le_sum fun a ha ↦ ?_
  have e : (((Fintype.card I).choose a.1 * (Fintype.card J).choose a.2 : ℕ) : ℝ) / 2 ^ m =
      (Fintype.card I).choose a.1 / 2 ^ a.1 * ((Fintype.card J).choose a.2 / 2 ^ a.2) := by
    rw [← mem_antidiagonal.mp ha, pow_add, Nat.cast_mul, mul_div_mul_comm]
  rw [e]
  exact mul_le_mul (h₁ a.1) (h₂ a.2) (by positivity) (mean_choose_nonneg (fun i ↦ w0 (.inl i)) a.1)

end ClearRows.Sets
