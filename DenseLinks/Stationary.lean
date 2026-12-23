module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary laws

Every finite Markov chain has a stationary law.
-/

public section

namespace DenseLinks

open Finset Matrix

/-- A finite Markov chain with transition probabilities `P i j` has a stationary law. -/
theorem exists_stationary {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → ι → ℝ)
    (h0 : ∀ i j, 0 ≤ P i j) (h1 : ∀ i, ∑ j, P i j = 1) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, ∑ i, p i * P i j = p j := by
  classical
  have hdet : (Matrix.of P - 1).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι)), ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, h1, Matrix.one_apply]
  obtain ⟨v, hv, hfix⟩ := exists_vecMul_eq_zero_iff.mpr hdet
  have hv' : ∀ j, ∑ i, v i * P i j = v j := by
    intro j
    have h := congrFun hfix j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h
    exact h
  have hle : ∀ j ∈ univ, |v j| ≤ ∑ i, |v i| * P i j := by
    intro j _
    calc |v j| = |∑ i, v i * P i j| := by rw [hv']
      _ ≤ ∑ i, |v i * P i j| := abs_sum_le_sum_abs _ _
      _ = ∑ i, |v i| * P i j := by simp only [abs_mul, abs_of_nonneg (h0 _ _)]
  have hsum : ∑ j, |v j| = ∑ j, ∑ i, |v i| * P i j := by
    rw [sum_comm]
    simp only [← mul_sum, h1, mul_one]
  have heq := (sum_eq_sum_iff_of_le hle).mp hsum
  have hpos : 0 < ∑ i, |v i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i, mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i ↦ |v i| / ∑ i, |v i|, fun i ↦ by positivity, ?_, fun j ↦ ?_⟩
  · rw [← sum_div, div_self hpos.ne']
  · beta_reduce
    rw [heq j (mem_univ j), sum_div]
    exact sum_congr rfl fun i _ ↦ by ring

end DenseLinks
