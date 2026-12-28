module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import MoreTransversals.Degree
import MoreTransversals.TiltMain

/-!
# Independent transversals at twice the maximum degree: single degrees

There are `n` rows of `2 * d` labels; label `a` of row `i` is the pair `(i, a)`. In a graph on the
labels every label has at most `d` neighbours. An independent transversal is a choice `f` of one
label in each row such that no two chosen labels are adjacent. The bounds here are for single `d`.
For moderate `d` (numerically up to about 5890) they are better than `(d / 6.5) ^ n`.
All statements are in the terms of Mathlib.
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
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h := MoreTransversals.count_degree (Potential.closed_cross hd G hdeg F hind hmove) hF
    (B := B) ha (by linarith) hB (by
      have e1 : 5 * (e + 1) - 4 = 5 * e + 1 := by omega
      have e2 : e + 1 - 1 = e := by omega
      have e3 : 28 * e = 4 * e * 7 := by omega
      rw [e1, e2, e3, pow_mul _ (4 * e) 7] at H
      push_cast at H
      convert H using 3 <;> ring_nf)
  simpa only [Fintype.card_fin] using h

open scoped Classical in
/-- The independent transversals form such a family. -/
theorem uniform_count {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 2 / 7) (hB : 0 ≤ B)
    (H : B ^ (7 * (5 * d - 4)) *
        ((1 + d * a) ^ d * (15 * d + 25 + 37 * d * a) ^ (4 * (d - 1))) ^ 7 ≤
      (0.89 * d ^ 7 * a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3) ^ (5 * d - 4) *
        (15 * d + 25) ^ (28 * (d - 1))) :
    B ^ n ≤ #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  refine closed_count hd G hdeg _ (Potential.nonempty_all hd G hdeg)
    (fun f hf ↦ (mem_filter.1 hf).2) (fun f hf i a ha ↦ mem_filter.2 ⟨mem_univ _,
      fun j k hjk e ↦ ?_⟩) ha ha' hB H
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

section examples

variable {n : ℕ}

set_option exponentiation.threshold 100000

open scoped Classical in
/-- Degree 10. -/
theorem count_ten (G : SimpleGraph (Fin n × Fin (2 * 10))) (hdeg : ∀ v, #{w | G.Adj v w} ≤ 10) :
    (5.02 : ℝ) ^ n ≤ #{f : Fin n → Fin (2 * 10) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} :=
  uniform_count (by norm_num) G hdeg (a := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

open scoped Classical in
/-- Degree 100. -/
theorem count_hundred (G : SimpleGraph (Fin n × Fin (2 * 100)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ 100) :
    (34 : ℝ) ^ n ≤ #{f : Fin n → Fin (2 * 100) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} :=
  uniform_count (by norm_num) G hdeg (a := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end examples

end CheckDegree

#print axioms CheckDegree.closed_count
#print axioms CheckDegree.uniform_count
#print axioms CheckDegree.count_ten
#print axioms CheckDegree.count_hundred
