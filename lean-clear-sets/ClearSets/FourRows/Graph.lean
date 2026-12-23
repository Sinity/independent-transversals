module

public import ClearSets.Basic
import ClearSets.FourRows.Main
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Four rows without conflict

The rows are the elements of `I`, and `μ i v` is the probability of the label `v` in the row `i`.
Conflicts are the edges of the graph `G` on the pairs `(i, v)`. A choice `x` takes one label from
each row, independently. By `System μ G` all loads are at most `1 / 2`.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The number of rows whose label has no conflict with the label of another row. -/
noncomputable def clearRows (G : SimpleGraph (I × V)) (x : I → V) : ℕ :=
  #{i | ∀ k, ¬ G.Adj (i, x i) (k, x k)}

/-- **The bound.** For `n ≥ 28` rows with all loads at most `1 / 2`, the mean number of sets of four
rows without conflict is at least `n.choose 4 / 16`. -/
theorem choose_four_le (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (hS : System μ G)
    (hn : 28 ≤ Fintype.card I) :
    ((Fintype.card I).choose 4 : ℝ) / 16 ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * ((clearRows G x).choose 4 : ℝ) := by
  let w (i : I) (p : I × V) : ℝ := if p.1 = i then μ i p.2 else 0
  have hw (i : I) (F : I × V → ℝ) : ∑ p, w i p * F p = ∑ v, μ i v * F (i, v) := by
    rw [Fintype.sum_prod_type, sum_eq_single i (fun j _ h ↦ by simp [w, h]) (by simp)]
    simp [w]
  let S : FourRows.System I (I × V) :=
    { prob := w
      prob_nonneg := fun i p ↦ by
        simp only [w]
        split_ifs
        exacts [hS.nonneg _ _, le_rfl]
      sum_prob := fun i ↦ by simpa [hS.sum_one] using hw i fun _ ↦ 1
      c := fun p q ↦ if G.Adj p q then 1 else 0
      c_eq := fun p q ↦ by split_ifs <;> simp
      c_symm := fun p q ↦ by simp only [G.adj_comm]
      c_self := fun p ↦ by simp }
  have half : FourRows.Half S := fun i p _ ↦ by
    refine le_trans ?_ (hS.sum_load p)
    refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase i)) fun k _ _ ↦ ?_)
    · refine (hw k fun q ↦ if G.Adj p q then 1 else 0).trans ?_
      simp [load]
    · exact sum_nonneg fun v _ ↦ by split_ifs <;> simp [hS.nonneg]
  have free (x : I → V) : FourRows.free S (fun i ↦ (i, x i)) = clearRows G x := by
    simp [FourRows.free, clearRows, S]
  refine (FourRows.le_expect (S := S) half hn).trans (le_of_eq ?_)
  refine (Fintype.sum_of_injective (fun (x : I → V) i ↦ (i, x i))
    (fun x y h ↦ funext fun i ↦ congrArg Prod.snd (congrFun h i)) _ _ (fun y hy ↦ ?_)
    fun x ↦ ?_).symm
  · obtain ⟨i, hi⟩ : ∃ i, (y i).1 ≠ i := by
      by_contra h
      push Not at h
      exact hy ⟨fun i ↦ (y i).2, funext fun i ↦ Prod.ext (h i).symm rfl⟩
    rw [prod_eq_zero (mem_univ i) (by simp [S, w, hi]), zero_mul]
  · beta_reduce
    rw [free]
    simp [S, w]

end ClearSets
