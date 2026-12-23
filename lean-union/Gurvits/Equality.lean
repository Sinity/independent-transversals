module

public import Gurvits.Permanent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Equality in van der Waerden's bound

The permanent of a doubly stochastic matrix `A` of order `n` is `n! / n ^ n` only if all entries of
`A` are `1 / n` (`permanent_eq_iff`).

Let `a i` be the entries of one column, and let `q` be the derivative of the polynomial
`∏ i, ∑ j, A i j * x j` in the variable of this column at the value `0`. Two applications of the
inequality of the means show that the capacity of `q` is at least `∏ i, (1 - a i) ^ (1 - a i)`. So
Gurvits's theorem for the `n - 1` other variables gives
`(n - 1)! / (n - 1) ^ (n - 1) * ∏ i, (1 - a i) ^ (1 - a i) ≤ A.permanent`. The function `s log s`
is strictly convex, and the numbers `1 - a i` have sum `n - 1`. Hence the left side is at least
`n! / n ^ n`, with equality only if all `a i` are equal.

This is the proof in Aigner and Ziegler, *Proofs from THE BOOK*, after Gurvits, and Laurent and
Schrijver. It was formalised before in chapter 24 of https://github.com/mo271/FormalBook (commit
7e17c86, Copyright 2022 Moritz Firsching, Apache License 2.0). This file adapts that proof to
`Gurvits.Capacity`; `coeff_one_prod_linear` is taken from there with small changes. It needs no
separate argument for matrices with zero entries.
-/

public section

open Finset MvPolynomial

namespace Gurvits

/-- Weighted inequality of the means for a linear form whose coefficients have sum `s`. For `s = 0`
both sides are `1`. -/
private theorem rpow_mul_prod_rpow_le {κ : Type*} [Fintype κ] {s : ℝ} {w y : κ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = s) (hy : ∀ j, 0 < y j) :
    s ^ s * ∏ j, y j ^ w j ≤ (∑ j, w j * y j) ^ s := by
  have h0 : 0 ≤ s := hs ▸ sum_nonneg fun j _ => hw j
  rcases h0.eq_or_lt with rfl | h
  · have h1 (j) : w j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hs j (mem_univ j)
    simp [h1]
  have hP : 0 ≤ ∏ j, y j ^ w j := prod_nonneg fun j _ => Real.rpow_nonneg (hy j).le _
  have h1 := Real.geom_mean_le_arith_mean_weighted univ (fun j => w j / s) y
    (fun j _ => div_nonneg (hw j) h.le) (by rw [← sum_div, hs, div_self h.ne'])
    fun j _ => (hy j).le
  have h2 : ∑ j, w j / s * y j = (∑ j, w j * y j) / s := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => div_mul_eq_mul_div ..
  have h3 : ∏ j, y j ^ (w j / s) = (∏ j, y j ^ w j) ^ s⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ fun j _ => Real.rpow_nonneg (hy j).le _]
    exact prod_congr rfl fun j _ => by rw [← Real.rpow_mul (hy j).le, div_eq_mul_inv]
  rw [h2, h3, le_div_iff₀ h] at h1
  have h4 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hP _) h0) h1 h0
  rwa [Real.mul_rpow (Real.rpow_nonneg hP _) h0, Real.rpow_inv_rpow hP h.ne', mul_comm] at h4

/-- The coefficient of `X` in a product of linear polynomials. -/
private theorem coeff_one_prod_linear {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ → ℝ) :
    (∏ i, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff 1 =
      ∑ i, a i * ∏ k ∈ univ.erase i, b k := by
  have h (q : Polynomial ℝ) : q.coeff 1 = (Polynomial.derivative q).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [h, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp [Polynomial.eval_prod]

/-- The derivative of the polynomial of a matrix in the first variable at the value `0`. -/
private theorem eval_coeff_one {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) :
    eval x ((finSuccEquiv ℝ n (Matrix.rowLinearProd A)).coeff 1) =
      ∑ i, A i 0 * ∏ k ∈ univ.erase i, ∑ j, A k j.succ * x j := by
  rw [← coeff_one_prod_linear, ← Polynomial.coeff_map]
  refine congrArg (fun p : Polynomial ℝ => p.coeff 1) (Polynomial.funext fun t => ?_)
  rw [← eval_eq_eval_mv_eval', Matrix.rowLinearProd, map_prod, Polynomial.eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_succ, Polynomial.eval_finsetSum]

/-- The capacity after one step, for a doubly stochastic matrix. -/
private theorem prod_rpow_le_capacity {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1))) :
    ∏ i, (1 - A i 0) ^ (1 - A i 0) ≤
      ((finSuccEquiv ℝ n (Matrix.rowLinearProd A)).coeff 1).capacity := by
  have h0 (i j) : 0 ≤ A i j := nonneg_of_mem_doublyStochastic hA
  have column (j) : ∑ i, A i j = 1 := sum_col_of_mem_doublyStochastic hA j
  have row (i) : ∑ j : Fin n, A i j.succ = 1 - A i 0 := by
    rw [← sum_row_of_mem_doublyStochastic hA i, Fin.sum_univ_succ, add_sub_cancel_left]
  refine le_capacity_of_forall fun x hx => ?_
  let L (i : Fin (n + 1)) : ℝ := ∑ j, A i j.succ * x j
  have hL (i) : 0 ≤ L i := sum_nonneg fun j _ => mul_nonneg (h0 _ _) (hx j).le
  have h1 : ∏ j, x j = ∏ i, ∏ j, x j ^ A i j.succ := by
    rw [prod_comm]
    exact prod_congr rfl fun j _ => by
      rw [← Real.rpow_sum_of_pos (hx j), column, Real.rpow_one]
  have h2 : ∏ i, L i ^ (1 - A i 0) = ∏ i, (∏ k ∈ univ.erase i, L k) ^ A i 0 := by
    simp_rw [← Real.finsetProd_rpow _ _ fun k _ => hL k]
    rw [prod_comm' (t' := univ) (s' := fun k => univ.erase k) (by simp [eq_comm])]
    refine prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_sum_of_nonneg (hL k) fun i _ => h0 i 0, sum_erase_eq_sub (mem_univ k), column]
  calc _ = ∏ i, ((1 - A i 0) ^ (1 - A i 0) * ∏ j, x j ^ A i j.succ) := by
        rw [h1, prod_mul_distrib]
    _ ≤ ∏ i, L i ^ (1 - A i 0) := prod_le_prod₀
        (fun i _ => mul_nonneg
          (Real.rpow_nonneg (row i ▸ sum_nonneg fun j _ => h0 _ _) _)
          (prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _))
        fun i _ => rpow_mul_prod_rpow_le (fun j => h0 _ _) (row i) hx
    _ ≤ ∑ i, A i 0 * ∏ k ∈ univ.erase i, L k := h2 ▸
        Real.geom_mean_le_arith_mean_weighted univ _ _ (fun i _ => h0 i 0) (column 0)
          fun i _ => prod_nonneg fun k _ => hL k
    _ = _ := (eval_coeff_one A x).symm

private theorem factorial_mul_prod_rpow_le {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1))) :
    (n.factorial : ℝ) / n ^ n * ∏ i, (1 - A i 0) ^ (1 - A i 0) ≤ A.permanent := by
  have h0 (i j) : 0 ≤ A i j := nonneg_of_mem_doublyStochastic hA
  have hnn := Matrix.rowLinearProd_coeff_nonneg h0
  have hrow (i) : ∃ j, 0 < A i j := by
    by_contra! h
    have h1 := sum_row_of_mem_doublyStochastic hA i
    linarith [sum_nonpos fun j (_ : j ∈ univ) => h j]
  have h1 := factorial_div_pow_mul_capacity_le_coeff
    (isRealStable_coeff_one_finSuccEquiv (Matrix.rowLinearProd_isRealStable h0 hrow) hnn)
    (fun m => (finSuccEquiv_coeff_coeff m (Matrix.rowLinearProd A) 1).symm ▸ hnn _)
    ((Matrix.rowLinearProd_isHomogeneous A).finSuccEquiv_coeff_isHomogeneous 1 n (add_comm 1 n))
  refine (mul_le_mul_of_nonneg_left (prod_rpow_le_capacity hA) (by positivity)).trans
    (h1.trans_eq ?_)
  rw [finSuccEquiv_coeff_coeff, ← Matrix.rowLinearProd_coeff_ones]
  exact congrArg (Matrix.rowLinearProd A).coeff
    (Finsupp.ext <| Fin.cases (by simp) fun _ => by simp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bound for the permanent of a doubly stochastic matrix of order `n + 1` by the entries of one
column. -/
theorem factorial_mul_prod_rpow_le_permanent {n : ℕ} (hn : Fintype.card ι = n + 1)
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) (j : ι) :
    (n.factorial : ℝ) / n ^ n * ∏ i, (1 - A i j) ^ (1 - A i j) ≤ A.permanent := by
  let e₀ := Fintype.equivFinOfCardEq hn
  let e := e₀.trans (Equiv.swap (e₀ j) 0)
  have he : e.symm 0 = j := e.symm_apply_eq.mpr (by simp [e])
  have h := factorial_mul_prod_rpow_le (A := A.submatrix e.symm e.symm)
    (reindex_mem_doublyStochastic (e₁ := e) (e₂ := e) hA)
  rw [permanent_submatrix_equiv] at h
  simp only [Matrix.submatrix_apply, he] at h
  rwa [e.symm.prod_comp fun i => (1 - A i j) ^ (1 - A i j)] at h

omit [DecidableEq ι] in
/-- Strict convexity of `s log s`: if `n + 1` nonnegative numbers have sum `n`, then the product of
the powers `x i ^ x i` is at most `(n / (n + 1)) ^ n` only if the numbers are equal. -/
private theorem eq_of_prod_rpow_self_le {n : ℕ} (hn : Fintype.card ι = n + 1) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n)
    (h : ∏ i, x i ^ x i ≤ ((n : ℝ) / (n + 1)) ^ n) (i k : ι) : x i = x k := by
  have hpos (i) : 0 < x i ^ x i := by
    rcases (hx i).eq_or_lt with h | h
    · simp [← h]
    · exact Real.rpow_pos_of_pos h _
  have hlog (i) : Real.log (x i ^ x i) = x i * Real.log (x i) := by
    rcases (hx i).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_rpow h _
  have h1 := Real.log_le_log (prod_pos fun i _ => hpos i) h
  rw [Real.log_prod fun i _ => (hpos i).ne', Real.log_pow] at h1
  simp only [hlog] at h1
  refine Real.strictConvexOn_mul_log.eq_of_le_map_sum (t := univ)
    (w := fun _ => ((n : ℝ) + 1)⁻¹) (fun _ _ => by positivity) ?_ (fun i _ => hx i) ?_
    (mem_univ i) (mem_univ k)
  · rw [sum_const, card_univ, hn, nsmul_eq_mul, Nat.cast_add_one]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [smul_eq_mul, ← mul_sum, hsum]
    rw [inv_mul_eq_div (_ : ℝ) (n : ℝ), div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr

/-- **Equality in van der Waerden's bound**: a doubly stochastic matrix of order `n` has permanent
`n! / n ^ n` if and only if all its entries are `1 / n`. -/
theorem permanent_eq_iff {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    A.permanent = ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ↔
      ∀ i j, A i j = 1 / Fintype.card ι := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have h1 := factorial_mul_prod_rpow_le_permanent hn hA j
    have h2 : ((n + 1).factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1) =
        (n.factorial : ℝ) / n ^ n * ((n : ℝ) / (n + 1)) ^ n := by
      have h3 : (n : ℝ) ^ n ≠ 0 := by
        rcases n.eq_zero_or_pos with rfl | h0
        · simp
        · positivity
      rw [Nat.factorial_succ, div_pow]
      push_cast
      field_simp
      ring
    rw [h, hn, h2] at h1
    have h3 : (0 : ℝ) < n.factorial / n ^ n := by
      rcases n.eq_zero_or_pos with rfl | h0
      · simp
      · positivity
    have column := sum_col_of_mem_doublyStochastic hA j
    have h4 (k) : A k j = A i j := by
      have := eq_of_prod_rpow_self_le hn (x := fun i => 1 - A i j)
        (fun i => sub_nonneg.mpr (le_one_of_mem_doublyStochastic hA))
        (by rw [sum_sub_distrib, column, sum_const, card_univ, hn]; simp)
        (le_of_mul_le_mul_left h1 h3) k i
      linarith
    rw [sum_congr rfl fun k _ => h4 k, sum_const, card_univ, nsmul_eq_mul] at column
    exact eq_one_div_of_mul_eq_one_right column
  · simp [Matrix.permanent, h, Fintype.card_perm, div_eq_mul_inv]

end Gurvits
