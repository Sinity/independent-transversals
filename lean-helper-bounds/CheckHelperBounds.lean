import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Helpers.Main

/-!
# Counting independent transversals with three helpers

Theorem 1 and Corollary 2 of `paper/helper-bounds.pdf`. All statements are in the terms of Mathlib.
Label `a` of row `i` is the pair `(i, a)`. Edges inside a row are allowed and count in the degree.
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
  Helpers.closed_count_471 hn hd G hdeg F hF hind hmove

open scoped Classical in
/-- There are more than `(d / 4.71) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d))) (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 4.71) ^ n <
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} :=
  Helpers.uniform_count_471 hn hd G hdeg

end HelperBounds

#print axioms HelperBounds.closed_count
#print axioms HelperBounds.uniform_count
