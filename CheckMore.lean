module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import MoreTransversals.Count

/-!
# Independent transversals at twice the maximum degree: the constant 6.5

There are `n` rows of `2 * d` labels; label `a` of row `i` is the pair `(i, a)`. In a graph on the
labels every label has at most `d` neighbours. An independent transversal is a choice `f` of one
label in each row such that no two chosen labels are adjacent. All statements are in the terms of
Mathlib.
-/

@[expose] public section

namespace CheckMore

open Finset

open scoped Classical in
/-- Let `F` be a nonempty family of independent transversals in which a label without neighbours
among the other chosen labels may always be written into its row. It has at least `(d / 6.5) ^ n`
members. So this holds for the transversals that can be reached from a given one by changing one
row at a time. -/
theorem closed_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F) :
    ((d : ℝ) / 6.5) ^ n ≤ #F := by
  simpa only [Fintype.card_fin] using
    MoreTransversals.count (Potential.closed_cross hd G hdeg F hind hmove) hF

open scoped Classical in
/-- There are at least `(d / 6.5) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 6.5) ^ n ≤
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  refine closed_count hd G hdeg _ (Potential.nonempty_all hd G hdeg)
    (fun f hf ↦ (mem_filter.1 hf).2) fun f hf i a ha ↦ mem_filter.2 ⟨mem_univ _, fun j k hjk e ↦ ?_⟩
  have h1 := (mem_filter.1 hf).2
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_of_ne hjk.symm] at e
    exact ha k hjk.symm e
  · rw [Function.update_of_ne hj] at e
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self] at e
      exact ha j hj e.symm
    · rw [Function.update_of_ne hk] at e
      exact h1 j k hjk e

end CheckMore

#print axioms CheckMore.uniform_count
#print axioms CheckMore.closed_count
