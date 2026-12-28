module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Independent transversals at twice the maximum degree: single degrees

There are `n` rows of `2 * d` labels; label `a` of row `i` is the pair `(i, a)`. In a graph on the
labels every label has at most `d` neighbours. An independent transversal is a choice `f` of one
label in each row such that no two chosen labels are adjacent. The bounds here are for single `d`.
For moderate `d` (numerically up to about 5890) they are better than `(d / 6.5) ^ n`.
The statements of `CheckDegree.lean` without proofs, for Comparator.
-/

@[expose] public section

namespace CheckDegree

open Finset

open scoped Classical in
/-- Let `F` be a nonempty family of independent transversals in which a label without neighbours
among the other chosen labels may always be written into its row. It has at least `B ^ n` members
if `B` satisfies the numerical inequality `H` for some `a` with `0 < a ≤ 2 / 7`. -/
theorem closed_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F)
    {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 2 / 7) (hB : 0 ≤ B)
    (H : B ^ (7 * (5 * d - 4)) *
        ((1 + d * a) ^ d * (15 * d + 25 + 37 * d * a) ^ (4 * (d - 1))) ^ 7 ≤
      (0.89 * d ^ 7 * a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3) ^ (5 * d - 4) *
        (15 * d + 25) ^ (28 * (d - 1))) :
    B ^ n ≤ #F := by
  sorry

open scoped Classical in
/-- The independent transversals form such a family. -/
theorem uniform_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 2 / 7) (hB : 0 ≤ B)
    (H : B ^ (7 * (5 * d - 4)) *
        ((1 + d * a) ^ d * (15 * d + 25 + 37 * d * a) ^ (4 * (d - 1))) ^ 7 ≤
      (0.89 * d ^ 7 * a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3) ^ (5 * d - 4) *
        (15 * d + 25) ^ (28 * (d - 1))) :
    B ^ n ≤ #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  sorry

section examples

variable {n : ℕ}

open scoped Classical in
/-- Degree 10. -/
theorem count_ten (G : SimpleGraph (Fin n × Fin (2 * 10))) (hdeg : ∀ v, #{w | G.Adj v w} ≤ 10) :
    (5.02 : ℝ) ^ n ≤ #{f : Fin n → Fin (2 * 10) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  sorry

open scoped Classical in
/-- Degree 100. -/
theorem count_hundred (G : SimpleGraph (Fin n × Fin (2 * 100)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ 100) :
    (34 : ℝ) ^ n ≤ #{f : Fin n → Fin (2 * 100) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  sorry

end examples

end CheckDegree
