module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import ConstantNine.Main

/-!
# Independent transversals at twice the maximum degree: the constant 9

There are `n` rows of `2 * d` labels; label `a` of row `i` is the pair `(i, a)`. In a graph on the
labels every label has at most `d` neighbours. An independent transversal is a choice `f` of one
label in each row such that no two chosen labels are adjacent. All statements are in the terms of
Mathlib.
-/

@[expose] public section

namespace CheckNine

open Finset

open scoped Classical in
/-- There are at least `(d / 9) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 9) ^ n ≤
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} :=
  ConstantNine.uniform_count' hd G hdeg

open scoped Classical in
/-- The same bound for every nonempty family `F` of independent transversals in which a label
without neighbours among the other chosen labels may always be written into its row. So it holds
for the transversals that can be reached from a given one by changing one row at a time. -/
theorem closed_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F) :
    ((d : ℝ) / 9) ^ n ≤ #F :=
  ConstantNine.closed_count hd G hdeg F hF hind hmove

end CheckNine

#print axioms CheckNine.uniform_count
#print axioms CheckNine.closed_count
