module

public import DegreeTwo.Theorems
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two consequences of the bound for maximum degree two

The rows are the elements of `R`, the row `r` has the labels `L r`, and `G` is a graph on all
labels. Edges inside a row play no role. `RingExamples.count G` is the number of independent
transversals, and `RingExamples.crossDegree G v` the number of neighbours of `v` in other rows.

* `larger_rows`: rows of at least four labels, and at most two neighbours for every label;
* `four_classes`: rows made of four classes, each with edges to at most two classes in other rows.
-/

namespace DegreeTwo
open Finset

variable {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- **Larger rows.** If the row `r` has `|L r| ≥ 4` labels and every label has at most two
neighbours in other rows, there are at least `2 ^ (n + 1) * ∏ r, |L r| / 4` independent
transversals. -/
theorem larger_rows (G : SimpleGraph (Σ r, L r)) (size : ∀ r, 4 ≤ Fintype.card (L r))
    (degree : ∀ v, RingExamples.crossDegree G v ≤ 2) :
    (2 : ℚ) ^ (Fintype.card R + 1) * ∏ r, (Fintype.card (L r) / 4 : ℚ) ≤ RingExamples.count G := by
  have h := RingExamples.larger_rows degreeTwoBound G size degree
  rw [prod_div_distrib, prod_const, card_univ, mul_div_assoc', div_le_iff₀ (by positivity),
    mul_comm (RingExamples.count G : ℚ)]
  exact_mod_cast h

/-- **Four classes.** If every row is split by `c` into four classes of `d / 2` labels and every
class has edges to at most two classes in other rows, there are at least `2 * d ^ n` independent
transversals. -/
theorem four_classes (G : SimpleGraph (Σ r, L r)) {d : ℕ} (even : Even d) (c : ∀ r, L r → Fin 4)
    (size : ∀ r k, {a | c r a = k}.ncard = d / 2)
    (degree : ∀ r k, {q : Σ _ : R, Fin 4 | q.1 ≠ r ∧
      ∃ a b, c r a = k ∧ c q.1 b = q.2 ∧ G.Adj ⟨r, a⟩ ⟨q.1, b⟩}.ncard ≤ 2) :
    2 * d ^ Fintype.card R ≤ RingExamples.count G := by
  have h := RingExamples.four_classes degreeTwoBound G c size fun v ↦ by
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (degree v.1 v.2)
    exact fun u hu ↦ ⟨hu.1, hu.2.2⟩
  rwa [Nat.two_mul_div_two_of_even even] at h

end DegreeTwo
