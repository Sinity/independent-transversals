module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Independent transversals at twice the maximum degree: the constant 6.5

The statements of `CheckMore.lean` without proofs, for Comparator.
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
  sorry

open scoped Classical in
/-- There are at least `(d / 6.5) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 6.5) ^ n ≤
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  sorry

end CheckMore
