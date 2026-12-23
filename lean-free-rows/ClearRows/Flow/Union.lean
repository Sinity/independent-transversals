module

public import ClearRows.Flow.System

/-!
# Unions of systems

The rows `I ⊕ J` fall into two parts without conflicts between them. Then the numbers of conflicts
in the two parts are independent, `genPoly` is the product of the two polynomials, and the
inequality (D) for the parts gives (D) for all rows.
-/

@[expose] public section

namespace ClearRows.Flow

open Finset Polynomial

variable {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype V]

lemma genPoly_sum (G : SimpleGraph V) {w : I ⊕ J → V → ℝ}
    (apart : ∀ i j u v, w (.inl i) u ≠ 0 → w (.inr j) v ≠ 0 → ¬ G.Adj u v) :
    genPoly G w = genPoly G (fun i ↦ w (.inl i)) * genPoly G (fun j ↦ w (.inr j)) := by
  classical
  rw [genPoly, genPoly, genPoly, sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow I J V).symm.sum_comp]
  refine sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  have hp : prob w ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y)) =
      prob (fun i ↦ w (.inl i)) x * prob (fun j ↦ w (.inr j)) y := by
    simp [prob, Equiv.sumArrowEquivProdArrow]
  rw [hp]
  by_cases hx : prob (fun i ↦ w (.inl i)) x = 0
  · simp [hx]
  by_cases hy : prob (fun j ↦ w (.inr j)) y = 0
  · simp [hy]
  have hxy (i : I) (j : J) : ¬ G.Adj (x i) (y j) :=
    apart i j _ _ (prod_ne_zero_iff.mp hx i (mem_univ i)) (prod_ne_zero_iff.mp hy j (mem_univ j))
  have hc : conflicts G ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y)) =
      conflicts G x + conflicts G y := by
    have h := two_mul_conflicts G ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y))
    have h1 (i : I) (j : J) : conf G (x i) (y j) = 0 := by simp [conf, hxy]
    have h2 (i : I) (j : J) : conf G (y j) (x i) = 0 := by simp [conf, G.adj_comm, hxy]
    simp only [Fintype.sum_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr, h1, h2, sum_const_zero, add_zero, zero_add,
      ← two_mul_conflicts] at h
    have h3 : (conflicts G ((Equiv.sumArrowEquivProdArrow I J V).symm (x, y)) : ℝ) =
      conflicts G x + conflicts G y := by linarith
    exact_mod_cast h3
  rw [hc, C_mul, pow_add]
  ring

/-- **Unions.** The inequality (D) passes to unions without conflicts between the parts. -/
theorem ineqD_union (G : SimpleGraph V) {w : I ⊕ J → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u)
    (apart : ∀ i j u v, w (.inl i) u ≠ 0 → w (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (h₁ : IneqD (Fintype.card I) (genPoly G fun i ↦ w (.inl i)))
    (h₂ : IneqD (Fintype.card J) (genPoly G fun j ↦ w (.inr j))) :
    IneqD (Fintype.card (I ⊕ J)) (genPoly G w) := by
  rw [genPoly_sum G apart, Fintype.card_sum]
  exact h₁.mul h₂ (fun _ ↦ eval_genPoly_nonneg G fun i ↦ w0 (.inl i))
    (fun _ ↦ eval_genPoly_nonneg G fun j ↦ w0 (.inr j))
    (fun _ ↦ eval_derivative_genPoly_nonneg G fun i ↦ w0 (.inl i))
    (fun _ ↦ eval_derivative_genPoly_nonneg G fun j ↦ w0 (.inr j))

end ClearRows.Flow
