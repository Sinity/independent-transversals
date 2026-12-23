module

public import Gurvits.Capacity
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

@[expose] public section

/-!
# Lower bounds for permanents

For a nonnegative matrix `A` and a doubly stochastic matrix `p` of order `n`, the permanent of `A`
is at least `n! / n ^ n * ∏ i, ∏ j, (A i j / p i j) ^ p i j`. For `A = p` this is van der Waerden's
conjecture, proved by Egorychev and Falikman: the permanent of a doubly stochastic matrix is at
least `n! / n ^ n`. The proof was formalised by the authors of cslib-frontier; the form with two
matrices is a small addition.
-/

namespace Gurvits
open Finset MvPolynomial

/-- Weighted inequality of the means for quotients: `∏ (y j / q j) ^ q j ≤ ∑ y j` if the weights
`q j` have sum `1`. -/
theorem prod_div_rpow_le_sum {κ : Type*} [Fintype κ] {q y : κ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) (hy : ∀ j, 0 ≤ y j) : ∏ j, (y j / q j) ^ q j ≤ ∑ j, y j := by
  refine (Real.geom_mean_le_arith_mean_weighted univ q (fun j => y j / q j) (fun j _ => hq j) hq1
    fun j _ => div_nonneg (hy j) (hq j)).trans (sum_le_sum fun j _ => ?_)
  rcases (hq j).eq_or_lt with h | h
  · simpa [← h] using hy j
  · exact (mul_div_cancel₀ _ h.ne').le

/-- From `CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks`. -/
theorem permanent_submatrix_equiv {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommSemiring R] (e : m ≃ n) (A : Matrix n n R) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [Matrix.permanent, Matrix.permanent, ← (Equiv.permCongr e).sum_comp]
  refine sum_congr rfl fun σ _ => ?_
  rw [← e.prod_comp]
  exact prod_congr rfl fun i _ => by simp [Equiv.permCongr_apply]

private theorem capacity_bound {n : ℕ} {A p : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hp : p ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * ∏ i, ∏ j, (A i j / p i j) ^ p i j ≤ A.permanent := by
  have hp0 : ∀ i j, 0 ≤ p i j := fun i j => nonneg_of_mem_doublyStochastic hp
  by_cases h : ∃ i j, 0 < p i j ∧ A i j = 0
  · obtain ⟨i, j, hij, h0⟩ := h
    have hz : ∏ i, ∏ j, (A i j / p i j) ^ p i j = 0 :=
      prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j)
        (by rw [h0, zero_div, Real.zero_rpow hij.ne']))
    rw [hz, mul_zero]
    exact sum_nonneg fun σ _ => prod_nonneg fun i _ => hA _ _
  push Not at h
  have hrow : ∀ i, ∃ j, 0 < A i j := fun i => by
    by_contra! H
    have h0 : ∀ j, p i j = 0 := fun j =>
      le_antisymm (not_lt.mp fun hj => h i j hj (le_antisymm (H j) (hA i j))) (hp0 i j)
    simpa [h0] using sum_row_of_mem_doublyStochastic hp i
  rw [← Matrix.rowLinearProd_coeff_ones A]
  refine (mul_le_mul_of_nonneg_left (le_capacity_of_forall fun x hx => ?_) (by positivity)).trans
    (factorial_div_pow_mul_capacity_le_coeff (Matrix.rowLinearProd_isRealStable hA hrow)
      (Matrix.rowLinearProd_coeff_nonneg hA) (Matrix.rowLinearProd_isHomogeneous A))
  have hx' : ∏ j, x j = ∏ i, ∏ j, x j ^ p i j := by
    rw [prod_comm]
    exact prod_congr rfl fun j _ => by
      rw [← Real.rpow_sum_of_pos (hx j), sum_col_of_mem_doublyStochastic hp j, Real.rpow_one]
  rw [hx', ← prod_mul_distrib, Matrix.rowLinearProd, map_prod]
  refine prod_le_prod₀ (fun i _ => mul_nonneg
    (prod_nonneg fun j _ => Real.rpow_nonneg (div_nonneg (hA i j) (hp0 i j)) _)
    (prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _)) fun i _ => ?_
  have := prod_div_rpow_le_sum (hp0 i) (sum_row_of_mem_doublyStochastic hp i)
    fun j => mul_nonneg (hA i j) (hx j).le
  simp only [map_sum, map_mul, eval_C, eval_X]
  refine le_trans (le_of_eq ?_) this
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← Real.mul_rpow (div_nonneg (hA i j) (hp0 i j)) (hx j).le, div_mul_eq_mul_div]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Capacity bound for permanents** (Gurvits). For a nonnegative matrix `A` and a doubly
stochastic matrix `p`. A factor with `p i j = 0` is `1`. -/
theorem factorial_div_pow_mul_prod_le_permanent {A p : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hp : p ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
      ∏ i, ∏ j, (A i j / p i j) ^ p i j ≤ A.permanent := by
  let e := Fintype.equivFin ι
  have h := capacity_bound (A := A.submatrix e.symm e.symm) (p := p.submatrix e.symm e.symm)
    (fun _ _ => hA _ _) (reindex_mem_doublyStochastic (e₁ := e) (e₂ := e) hp)
  rw [permanent_submatrix_equiv] at h
  refine le_trans (le_of_eq ?_) h
  rw [← e.symm.prod_comp]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← e.symm.prod_comp]
  rfl

/-- **Van der Waerden's conjecture** (theorem of Egorychev and Falikman): the permanent of a doubly
stochastic matrix of order `n` is at least `n! / n ^ n`. -/
theorem factorial_div_pow_le_permanent {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤ A.permanent := by
  refine le_trans (le_of_eq ?_) (factorial_div_pow_mul_prod_le_permanent
    (fun i j => nonneg_of_mem_doublyStochastic hA) hA)
  rw [prod_eq_one fun i _ => prod_eq_one fun j _ => ?_, mul_one]
  by_cases h : A i j = 0
  · rw [h, Real.rpow_zero]
  · rw [div_self h, Real.one_rpow]

end Gurvits
