module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Eight rows: statements

The two theorems of `EightBKO.lean`, stated with `sorry` and with Mathlib definitions only. The
proofs are in `EightBKO.lean`; a checker can compare the two files. The comments there explain
the statements.
-/

public section

open Finset
open scoped Classical

theorem weighted_eight_bko {L : Fin 8 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i))
    (hw : ∀ x, 0 ≤ w x) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (mass : ∀ x, ∑ y with y.1 ≠ x.1 ∧ G.Adj x y, w y ≤ 1 / 2) :
    let p : ℝ := ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩,
      ∏ i, w ⟨i, x i⟩
    1 ≤ 128 * p ∧ (128 * p = 1 ↔
      ∃ A : ∀ i, Set {x : L i // 0 < w ⟨i, x⟩},
        (∀ i, ∑ x with x ∈ A i, w ⟨i, x.val⟩ = 1 / 2) ∧
        ∃ pos : Equiv.Perm (Fin 8), ∀ i j
          (x : {x : L i // 0 < w ⟨i, x⟩}) (y : {y : L j // 0 < w ⟨j, y⟩}), i ≠ j →
            (G.Adj ⟨i, x.val⟩ ⟨j, y.val⟩ ↔
              (pos j = pos i + 1 ∧ x ∈ A i ∧ y ∉ A j) ∨
              (pos i = pos j + 1 ∧ y ∈ A j ∧ x ∉ A i))) :=
  sorry

theorem counting_eight_bko {L : Fin 8 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ i, Nat.card (L i) = 2 * d) (G : SimpleGraph (Σ i, L i))
    (degree : ∀ x, {y | y.1 ≠ x.1 ∧ G.Adj x y}.ncard ≤ d) :
    let t := {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard
    2 * d ^ 8 ≤ t ∧ (t = 2 * d ^ 8 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, (A i).ncard = d) ∧
        ∃ pos : Equiv.Perm (Fin 8), ∀ i j x y, i ≠ j →
          (G.Adj ⟨i, x⟩ ⟨j, y⟩ ↔
            (pos j = pos i + 1 ∧ x ∈ A i ∧ y ∉ A j) ∨
            (pos i = pos j + 1 ∧ y ∈ A j ∧ x ∉ A i))) :=
  sorry
