import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-!
# Counting independent transversals with three helpers

The statements of `CheckHelperBounds.lean` without proofs, for Comparator.
-/

namespace HelperBounds

open Finset

open scoped Classical in
/-- There are `n` rows of `2 * d` labels, and every label has at most `d` neighbours. Let `F` be a
nonempty family of independent transversals in which a label without neighbours among the other
chosen labels may always be written into its row. It has more than `(d / 4.71) ^ n` members. So
this holds for the transversals that can be reached from a given one by changing one row at a
time. -/
theorem closed_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F) :
    ((d : ℝ) / 4.71) ^ n < #F :=
  by sorry

open scoped Classical in
/-- There are more than `(d / 4.71) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d))) (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 4.71) ^ n <
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} :=
  by sorry

end HelperBounds
