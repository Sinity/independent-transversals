module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import MoreTransversals.TiltMain

/-!
# Minimizing agreements between independent transversals

There are `n` rows of `2 * d` labels; label `a` of row `i` is the pair `(i, a)`. In a graph on the
labels every label has at most `d` neighbours. `F` is a family of independent transversals in which
a label without neighbours among the other chosen labels may always be written into its row.

`Q` is any nonnegative weight on the choices of one label in every row, and
`V X = ∑ τ, Q τ * (1 + s) ^ (number of rows in which X and τ agree)`.
Let `X` have the least `V` in `F`. The first three theorems bound from below the sum over the rows
`i` of the same sums in which row `i` is not counted. In the last two theorems no `Q` occurs.
All statements are in the terms of Mathlib.
-/

@[expose] public section

namespace CheckTilt

open Finset

section tilt

variable {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
  (F : Finset (Fin n → Fin (2 * d)))
  (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
  (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F)
  (Q : (Fin n → Fin (2 * d)) → ℝ) (hQ : ∀ τ, 0 ≤ Q τ) (s : ℝ) (hs : 0 < s)
  (X : Fin n → Fin (2 * d)) (hX : X ∈ F)
  (hmin : ∀ Y ∈ F, ∑ τ, Q τ * (1 + s) ^ #{i | X i = τ i} ≤ ∑ τ, Q τ * (1 + s) ^ #{i | Y i = τ i})
include hd hind hmove hQ hs hX hmin

open scoped Classical in
theorem tilt_low (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (hs' : 7 * s ≤ 2 * d) :
    n * (d * (10 * d + 7 * s)) * ∑ τ, Q τ * (1 + s) ^ #{i | X i = τ i} ≤
      7 * (2 * d + s) * (d + s) *
        ∑ i, ∑ τ, Q τ * (1 + s) ^ #{j | j ≠ i ∧ X j = τ j} := by
  have h := Potential.bound_low (Potential.closed_cross hd G hdeg F hind hmove) hX hQ hs
    (fun Y hY ↦ by simpa only [Potential.pot_univ_eq] using hmin Y hY) hs'
  simpa only [Potential.pot_univ_eq, Potential.pot_erase_eq, Fintype.card_fin] using h

open scoped Classical in
theorem tilt_mid (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (hs' : s ≤ d) :
    n * (d * (7 * d + 5 * s)) * ∑ τ, Q τ * (1 + s) ^ #{i | X i = τ i} ≤
      5 * (2 * d + s) * (d + s) *
        ∑ i, ∑ τ, Q τ * (1 + s) ^ #{j | j ≠ i ∧ X j = τ j} := by
  have h := Potential.bound_mid (Potential.closed_cross hd G hdeg F hind hmove) hX hQ hs
    (fun Y hY ↦ by simpa only [Potential.pot_univ_eq] using hmin Y hY) hs'
  simpa only [Potential.pot_univ_eq, Potential.pot_erase_eq, Fintype.card_fin] using h

open scoped Classical in
theorem tilt_high (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (hs' : d ≤ s) :
    n * (3 * d * (d + s)) * ∑ τ, Q τ * (1 + s) ^ #{i | X i = τ i} ≤
      (2 * d + s) * (2 * d + 3 * s) *
        ∑ i, ∑ τ, Q τ * (1 + s) ^ #{j | j ≠ i ∧ X j = τ j} := by
  have h := Potential.bound_high (Potential.closed_cross hd G hdeg F hind hmove) hX hQ hs
    (fun Y hY ↦ by simpa only [Potential.pot_univ_eq] using hmin Y hY) hs'
  simpa only [Potential.pot_univ_eq, Potential.pot_erase_eq, Fintype.card_fin] using h

end tilt

open scoped Classical in
/-- With one helper: the cube of the number of members of a closed family. -/
theorem closed_count_cube {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → Function.update f i a ∈ F) :
    ((2 * d + 1) * (4 * d + 1)) ^ n ≤ 27 ^ n * #F ^ 3 := by
  simpa only [Fintype.card_fin] using
    Potential.count_three (Potential.closed_cross hd G hdeg F hind hmove) hF

open scoped Classical in
/-- With one helper: the cube of the number of independent transversals. -/
theorem count_cube {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((2 * d + 1) * (4 * d + 1)) ^ n ≤
      27 ^ n * #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} ^ 3 := by
  refine closed_count_cube hd G hdeg _ (Potential.nonempty_all hd G hdeg)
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

end CheckTilt

#print axioms CheckTilt.tilt_low
#print axioms CheckTilt.tilt_mid
#print axioms CheckTilt.tilt_high
#print axioms CheckTilt.closed_count_cube
#print axioms CheckTilt.count_cube
