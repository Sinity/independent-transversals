module

public import ClearRows.Flow.System
public import ClearRows.Trees.Construction

/-!
# The systems as graphs on the labels

The label `u` of the row `i` becomes the vertex `(i, u)` of a graph, and the row `i` has the weight
`w i u` on the labels `(i, u)`.

* `eval_zero`, `eval_derivative_zero`: the values of `F = E t ^ h` and `F'` at zero are the
  probabilities of no conflict and of exactly one conflict.
* `chance_zero`, `le_chance_one`: these probabilities for a graph from labels in `Fin 3`.
-/

@[expose] public section

namespace ClearRows.Trees

open Finset Polynomial Flow

noncomputable section

/-- The probability of exactly `m` conflicts. -/
def chance {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (G : SimpleGraph V)
    (w : I → V → ℝ) (m : ℕ) : ℝ :=
  ∑ x : I → V with conflicts G x = m, prob w x

section

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (G : SimpleGraph V) (w : I → V → ℝ)

lemma eval_zero : (genPoly G w).eval 0 = chance G w 0 := by
  rw [genPoly, eval_finsetSum, chance, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, zero_pow_eq, mul_ite, mul_one, mul_zero]

lemma eval_derivative_zero : (genPoly G w).derivative.eval 0 = chance G w 1 := by
  rw [genPoly, derivative_sum, eval_finsetSum, chance, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  rcases conflicts G x with _ | _ | m <;> simp

end

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → Fin 3 → ℝ}
  {c : I × Fin 3 → I × Fin 3 → Prop}

/-- The graph of the conflicts. -/
def Valid.graph (h : Valid w c) : SimpleGraph (I × Fin 3) where
  Adj := c
  symm := ⟨h.symm⟩
  loopless := ⟨fun a ↦ h.row a.1 a.2 a.2⟩

/-- The weights of the vertices. -/
def lift (w : I → Fin 3 → ℝ) (i : I) (a : I × Fin 3) : ℝ := if a.1 = i then w i a.2 else 0

lemma sum_lift_row (i : I) (f : I × Fin 3 → ℝ) :
    ∑ a, lift w i a * f a = ∑ u, w i u * f (i, u) := by
  rw [Fintype.sum_prod_type, sum_eq_single i (fun j _ hj ↦ by simp [lift, hj]) (by simp)]
  simp [lift]

lemma sum_lift (f : (I → I × Fin 3) → ℝ) : ∑ x : I → I × Fin 3, (∏ i, lift w i (x i)) * f x =
    ∑ y : I → Fin 3, (∏ i, w i (y i)) * f fun i ↦ (i, y i) := by
  symm
  refine sum_of_injOn (fun y i ↦ (i, y i)) (fun y _ z _ h ↦ ?_) (by simp) (fun x _ hx ↦ ?_) ?_
  · exact funext fun i ↦ congrArg Prod.snd (congrFun h i)
  · obtain ⟨i, hi⟩ : ∃ i, (x i).1 ≠ i := by
      by_contra h
      push Not at h
      exact hx ⟨fun i ↦ (x i).2, by simp, funext fun i ↦ Prod.ext (h i).symm rfl⟩
    rw [prod_eq_zero (mem_univ i) (by simp [lift, hi]), zero_mul]
  · simp [lift]

lemma chance_lift (h : Valid w c) (m : ℕ) : chance h.graph (lift w) m =
    ∑ y : I → Fin 3, (∏ i, w i (y i)) *
      if conflicts h.graph (fun i ↦ (i, y i)) = m then 1 else 0 := by
  rw [← sum_lift fun x ↦ if conflicts h.graph x = m then 1 else 0, chance, sum_filter]
  simp only [prob, mul_ite, mul_one, mul_zero]

open scoped Classical in
lemma chance_zero (h : Valid w c) : chance h.graph (lift w) 0 = pr w (Ok c) := by
  rw [chance_lift, pr]
  refine sum_congr rfl fun y _ ↦ ?_
  have iff : conflicts h.graph (fun i ↦ (i, y i)) = 0 ↔ Ok c y := by
    rw [conflicts, Set.ncard_eq_zero, SimpleGraph.edgeSet_eq_empty, SimpleGraph.ext_iff, funext_iff]
    simp only [funext_iff]
    exact forall₂_congr fun i j ↦ by simp [Valid.graph]
  exact congrArg _ (if_congr iff rfl rfl)

lemma le_chance_one (h : Valid w c) : pr w (One c) ≤ chance h.graph (lift w) 1 := by
  rw [chance_lift, pr]
  refine sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ ↦ h.nonneg i _)
  by_cases hy : One c y
  · obtain ⟨i, j, hc, h1⟩ := id hy
    have one : conflicts h.graph (fun i ↦ (i, y i)) = 1 := by
      rw [conflicts, Set.ncard_eq_one]
      refine ⟨s(i, j), Set.ext fun e ↦ ?_⟩
      induction e with
      | _ i' j' =>
        rw [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨h1 i' j', ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hc, h.symm _ _ hc]
    simp [one, hy]
  · simp only [hy, ite_false]
    split_ifs <;> norm_num

end

end ClearRows.Trees
