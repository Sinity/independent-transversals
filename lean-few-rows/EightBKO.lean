module

public import CheckEight
import Mathlib.Tactic.Linarith

/-!
# Theorem 1.7: the statements, with Mathlib definitions only

There are eight rows of labels `L 0, ..., L 7` and a graph `G` on all labels. Edges inside a row
play no role.

* `weighted_eight_bko`: the rows carry nonnegative weights of sum 1, and the neighbours of every
  label in the other rows have total weight at most `1 / 2`. One label is drawn from every row,
  independently, and `p` is the probability that no two of them are adjacent. Then `1 ≤ 128 * p`,
  with equality exactly if the labels of positive weight form a ring: `pos` numbers the rows around
  a circle, `A i` is a half of weight `1 / 2` of row `i`, and the labels in `A i` are joined to
  the labels outside `A j` in the next row `j`, and to no others.
* `counting_eight_bko`: for rows of `2 * d` labels, `0 < d`, in which every label has at most `d`
  neighbours in the other rows, there are at least `2 * d ^ 8` independent transversals, with
  equality exactly for the ring with halves of `d` labels.

Developed by OpenAI Codex and Anthropic Claude under Sinity's direction.
-/

public section

open Finset
open scoped Classical

private theorem scaleEight {p : ℝ} {R : Prop} (bound : 2 / 2 ^ 8 ≤ p)
    (criterion : p = 2 / 2 ^ 8 ↔ R) :
    1 ≤ 128 * p ∧ (128 * p = 1 ↔ R) := by
  refine ⟨by linarith, Iff.trans ?_ criterion⟩
  constructor <;> intro h <;> linarith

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
  scaleEight (eight_weighted_rows w hw total G mass)
    (eight_weighted_rows_support_eq_iff w hw total G mass)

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
  ⟨eight_rows d size G degree, (eight_rows_eq_iff hd size G degree)⟩

#print weighted_eight_bko
#print counting_eight_bko
#print axioms weighted_eight_bko
#print axioms counting_eight_bko
