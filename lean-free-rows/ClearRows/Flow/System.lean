module

public import ClearRows.Flow.Analysis
public import ClearRows.Systems.Conflicts
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The number of conflicts

`conflicts G x` counts the pairs of rows whose labels are in conflict in the choice `x`.

* `genPoly`: the polynomial `F t = E t ^ h`, where `h` is the number of conflicts.
* `two_div_le_of_ineqD`: the inequality (D) for `F` gives `P(h = 0) ≥ 2 / 2 ^ n`.
-/

@[expose] public section

namespace ClearRows.Flow

open Finset Polynomial

variable {I V : Type*}

/-- The number of conflicts among the chosen labels. -/
noncomputable def conflicts (G : SimpleGraph V) (x : I → V) : ℕ := (G.comap x).edgeSet.ncard

variable [Fintype I]

lemma two_mul_conflicts (G : SimpleGraph V) [DecidableRel G.Adj] (x : I → V) :
    2 * (conflicts G x : ℝ) = ∑ i, ∑ j, conf G (x i) (x j) := by
  classical
  have h := (G.comap x).sum_degrees_eq_twice_card_edges
  rw [conflicts, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : 2 * (#(G.comap x).edgeFinset : ℝ) = ∑ i, ((G.comap x).degree i : ℝ) := by
    exact_mod_cast h.symm
  rw [h2]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [conf, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

lemma conflicts_eq_zero {G : SimpleGraph V} {x : I → V} :
    conflicts G x = 0 ↔ ∀ i j, ¬ G.Adj (x i) (x j) := by
  rw [conflicts, Set.ncard_eq_zero, SimpleGraph.edgeSet_eq_empty, SimpleGraph.ext_iff,
    funext_iff]
  simp [funext_iff]

/-- The number of conflicts does not depend on the names of the rows. -/
lemma conflicts_comp {J : Type*} [Fintype J] (G : SimpleGraph V) (x : I → V) (e : J ≃ I) :
    conflicts G (x ∘ e) = conflicts G x := by
  classical
  have h : 2 * (conflicts G (x ∘ e) : ℝ) = 2 * conflicts G x := by
    rw [two_mul_conflicts, two_mul_conflicts, ← e.sum_comp]
    exact sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ conf G (x (e i)) (x j)
  exact_mod_cast mul_left_cancel₀ two_ne_zero h

variable [DecidableEq I] [Fintype V]

/-- The polynomial `F t = E t ^ h`. -/
noncomputable def genPoly (G : SimpleGraph V) (w : I → V → ℝ) : ℝ[X] :=
  ∑ x : I → V, C (prob w x) * X ^ conflicts G x

lemma genPoly_comp {J : Type*} [Fintype J] [DecidableEq J] (G : SimpleGraph V) (w : I → V → ℝ)
    (e : J ≃ I) : genPoly G (w ∘ e) = genPoly G w := by
  rw [genPoly, genPoly, ← (e.arrowCongr (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  have h : e.arrowCongr (Equiv.refl V) x = x ∘ e.symm := rfl
  rw [h, conflicts_comp, prob, prob, ← e.prod_comp]
  simp

lemma eval_genPoly (G : SimpleGraph V) (w : I → V → ℝ) (t : ℝ) :
    (genPoly G w).eval t = ∑ x, prob w x * t ^ conflicts G x := by
  simp [genPoly, eval_finsetSum]

lemma eval_genPoly_nonneg (G : SimpleGraph V) {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (genPoly G w).eval t := by
  rw [eval_genPoly]
  exact sum_nonneg fun x _ ↦ mul_nonneg (prob_nonneg w0 x) (pow_nonneg ht _)

lemma eval_derivative_genPoly_nonneg (G : SimpleGraph V) {w : I → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (genPoly G w).derivative.eval t := by
  simp only [genPoly, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X]
  exact sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg (prob_nonneg w0 x) (Nat.cast_nonneg _)) (pow_nonneg ht _)

/-- The inequality (D) gives the bound for the probability of no conflict. -/
theorem two_div_le_of_ineqD [Nonempty I] (G : SimpleGraph V) [DecidableRel G.Adj] {w : I → V → ℝ}
    (w1 : ∀ i, ∑ u, w i u = 1) (h : IneqD (Fintype.card I) (genPoly G w)) :
    2 / 2 ^ Fintype.card I ≤ ∑ x with ∀ i j, ¬ G.Adj (x i) (x j), prob w x := by
  refine (h.bound Fintype.card_ne_zero (by simp [eval_genPoly, sum_prob w1])).trans_eq ?_
  rw [eval_genPoly, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [← conflicts_eq_zero, zero_pow_eq, mul_ite, mul_one, mul_zero]

end ClearRows.Flow
