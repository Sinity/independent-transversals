module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi

/-! The statements of `CheckExamples.lean` without proofs, for Comparator. -/

@[expose] public section

namespace UnionExamples

open Finset

/-- **Classes give equality, for every `n`.** `c` is the class of a label. -/
theorem classes_count {n s : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)]
    (G : SimpleGraph (Σ i, L i)) (c : (Σ i, L i) → Fin n)
    (size : ∀ i k, {a | c ⟨i, a⟩ = k}.ncard = s)
    (conflict : ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v)) :
    (∀ i, Nat.card (L i) = n * s) ∧
    (∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ n * s) ∧
    {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = n.factorial * s ^ n := by
  sorry

/-- The cycle through `2 m` labels, alternately in two rows of `m` labels: label `a` of row `0` is
in conflict with the labels `a` and `a + 1` of row `1`. -/
def cycle (m : ℕ) [NeZero m] : SimpleGraph (Σ _ : Fin 2, Fin m) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)) ∨
    (v.1 = 0 ∧ u.1 = 1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1))
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> exact absurd (h1.symm.trans h2) (by decide)⟩

instance (m : ℕ) [NeZero m] : DecidableRel (cycle m).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The hexagon.** Two rows of three labels. A label together with its conflicts has only three
labels, but only `3` of the `9` choices are without conflict, less than one half. -/
theorem hexagon : (∀ u, #{x | x = u ∨ (cycle 3).Adj u x} = 3) ∧
    #{x : Fin 2 → Fin 3 | ∀ i j, i ≠ j → ¬ (cycle 3).Adj ⟨i, x i⟩ ⟨j, x j⟩} = 3 := by
  sorry

/-- **The cycle of eight labels.** Two rows of four labels. The union condition holds, exactly half
of the `16` choices are without conflict, and the labels do not fall into classes such that two
labels of different rows are in conflict exactly if they are in the same class. -/
theorem octagon : (∀ u v, u.1 ≠ v.1 → (cycle 4).Adj u v →
      #{x | (x.1 ≠ u.1 ∧ (cycle 4).Adj u x) ∨ (x.1 ≠ v.1 ∧ (cycle 4).Adj v x)} ≤ 4) ∧
    2 * #{x : Fin 2 → Fin 4 | ∀ i j, i ≠ j → ¬ (cycle 4).Adj ⟨i, x i⟩ ⟨j, x j⟩} = 4 ^ 2 ∧
    ¬ ∃ (K : Type) (c : (Σ _ : Fin 2, Fin 4) → K),
      ∀ u v, u.1 ≠ v.1 → ((cycle 4).Adj u v ↔ c u = c v) := by
  sorry

/-- `Q`: the sum over all sets `S` of two labels without conflicts, possibly in one row, of the
product of `x (row of v) / m` over the labels `v` of `S`. There are two rows of `m` labels. -/
noncomputable def Q {m : ℕ} (G : SimpleGraph (Σ _ : Fin 2, Fin m)) [DecidableRel G.Adj]
    (x : Fin 2 → ℂ) : ℂ :=
  ∑ S ∈ univ.powersetCard 2 with ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v, ∏ v ∈ S, x v.1 / m

/-- Two rows of four labels and two classes, each with two labels in every row. -/
def twoClasses : SimpleGraph (Σ _ : Fin 2, Fin 4) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.val / 2 = v.2.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel twoClasses.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- For two classes `Q = (3 x² + 4 x y + 3 y²) / 8`, and it is not stable: it has a zero at which
both variables have positive imaginary part. -/
theorem two_classes_not_stable :
    (∀ x, Q twoClasses x = (3 * x 0 ^ 2 + 4 * (x 0 * x 1) + 3 * x 1 ^ 2) / 8) ∧
    ∃ x : Fin 2 → ℂ, (∀ i, 0 < (x i).im) ∧ Q twoClasses x = 0 := by
  sorry

/-- For the hexagon `Q = (x² + x y + y²) / 3`. -/
theorem hexagon_Q (x : Fin 2 → ℂ) :
    Q (cycle 3) x = (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) / 3 := by
  sorry

/-- The conflicts between bits `0` and `1` and between bits `2` and `3` that are equal. -/
def bits : SimpleGraph (Σ _ : Fin 4, Fin 2) where
  Adj u v := u.1 ≠ v.1 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.2 = v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel bits.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Four bits.** Four rows of two labels, the values of four bits. Among the `8` choices with odd
sum any three bits take each of their `8` values exactly once, so they are independent and uniform.
Every label is in conflict with exactly one label, half of a row, and the union condition holds. But
every such choice contains exactly one conflict. -/
theorem four_bits : #{x : Fin 4 → Fin 2 | (∑ i, (x i).val) % 2 = 1} = 8 ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, #{x : Fin 4 → Fin 2 |
      (∑ i, (x i).val) % 2 = 1 ∧ x i = a ∧ x j = b ∧ x k = c} = 1) ∧
    (∀ u, #{x | bits.Adj u x} = 1) ∧
    (∀ u v, u.1 ≠ v.1 → bits.Adj u v →
      #{x | (x.1 ≠ u.1 ∧ bits.Adj u x) ∨ (x.1 ≠ v.1 ∧ bits.Adj v x)} ≤ 2) ∧
    ∀ x : Fin 4 → Fin 2, (∑ i, (x i).val) % 2 = 1 →
      #{e : Fin 4 × Fin 4 | e.1 < e.2 ∧ bits.Adj ⟨e.1, x e.1⟩ ⟨e.2, x e.2⟩} = 1 := by
  sorry

end UnionExamples
