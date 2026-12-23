module

public import ClearRows.Trees.System
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The inequality (D) is false

* `exists_system`: the systems, as graphs on labels.
* `le_of_bound`: a constant `b` with `K'' ≤ b * K` is at least twice the quotient of the
  probabilities of one conflict and of no conflict.
* `eventually_lt`: a polynomial in the number of rows is below that for large trees.
-/

@[expose] public section

namespace ClearRows.Trees

open Finset Polynomial Real Flow

/-- **The systems.** -/
theorem exists_system (k : ℕ) : ∃ (I V : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : I → V → ℝ),
      3 * Fintype.card I = 106 * 4 ^ k + 5 ∧
      (∀ i u, 0 ≤ w i u) ∧ (∀ i, ∑ u, w i u = 1) ∧
      Half G w ∧
      0 < chance G w 0 ∧ 9 * 2 ^ 2 ^ k * chance G w 0 ≤ chance G w 1 := by
  classical
  obtain ⟨I, _, _, w, c, hI, h, h0, h1⟩ := exists_trees k
  have nonneg (i : I) (a : I × Fin 3) : 0 ≤ lift w i a := by
    rw [lift]
    split_ifs
    exacts [h.nonneg _ _, le_rfl]
  refine ⟨I, I × Fin 3, inferInstance, inferInstance, inferInstance, h.graph, inferInstance,
    lift w, hI, nonneg, fun i ↦ ?_, fun i a ha ↦ ?_, ?_, ?_⟩
  · have e := sum_lift_row (w := w) i fun _ ↦ 1
    simp only [mul_one] at e
    rw [e, h.sum_one]
  · refine le_trans ?_ (h.load_le a)
    rw [sum_load]
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ ↦
      rowLoad_nonneg nonneg j a).trans_eq (sum_congr rfl fun j _ ↦ ?_)
    exact sum_lift_row j _
  · rwa [chance_zero]
  · rw [chance_zero]
    exact h1.trans (le_chance_one h)

/-- **The constant.** -/
theorem le_of_bound {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {G : SimpleGraph V}
    {w : I → V → ℝ} {n : ℕ} {a b : ℝ} (h0 : 0 < chance G w 0)
    (h1 : a * chance G w 0 ≤ chance G w 1) (h : ∀ x, 0 < x →
      deriv (deriv fun x ↦ cosh x ^ n * (genPoly G w).eval (tanh x ^ 2)) x ≤
        b * (cosh x ^ n * (genPoly G w).eval (tanh x ^ 2))) : 2 * a ≤ b := by
  have h2 := le_of_deriv_le h
  rw [eval_zero, eval_derivative_zero] at h2
  have h3 : 0 ≤ n * chance G w 0 := by positivity
  exact le_of_mul_le_mul_right (by linarith) h0

/-- **The growth.** -/
theorem eventually_lt (p : ℝ[X]) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ n : ℕ, 3 * n = 106 * 4 ^ k + 5 →
    p.eval (n : ℝ) < 2 * (9 * 2 ^ 2 ^ k) := by
  have pos : 0 < log 2 := log_pos one_lt_two
  -- The number of rows is a polynomial in `y = 2 ^ k * log 2`, and `2 ^ 2 ^ k = exp y`.
  let q := p.comp (C (106 / 3 / log 2 ^ 2) * X ^ 2 + C (5 / 3))
  have lim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * log 2) .atTop .atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const pos
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.mp
    ((q.tendsto_div_exp_atTop.comp lim).eventually (gt_mem_nhds one_pos))
  refine ⟨k₀, fun k h n hn ↦ ?_⟩
  have h1 := hk k h
  have e1 : exp (2 ^ k * log 2) = 2 ^ 2 ^ k := by
    rw [show (2 : ℝ) ^ k * log 2 = (2 ^ k : ℕ) * log 2 by push_cast; rfl, exp_natCast_mul,
      exp_log two_pos]
  have e2 : q.eval (2 ^ k * log 2) = p.eval (n : ℝ) := by
    have hn' : (3 : ℝ) * n = 106 * 4 ^ k + 5 := by exact_mod_cast hn
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    rw [mul_pow]
    field_simp
    linarith
  rw [Function.comp_apply, e1, e2, div_lt_one (by positivity)] at h1
  have h2 : (0 : ℝ) < 2 ^ 2 ^ k := by positivity
  linarith

end ClearRows.Trees
