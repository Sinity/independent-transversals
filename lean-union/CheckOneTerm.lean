module

public import OneTerm

/-!
# The verified statements, from Mathlib definitions only

There are `n` rows of labels, `L i` is the set of labels of the row `i`, with weights `w ≥ 0` of sum
`1` in every row. Two labels of different rows are in conflict if they are adjacent in the graph
`G`.

* `noConflict w G` is the probability that independent labels from the rows have no conflict.
* `unionTerm w G` is the mean value of `1 - m(N(x) ∪ N(y))`, counted only if `x ~ y` and `x' ~ y`.
  Here `x` and `x'` are independent labels of a random row and `y` is a label of a random other row,
  `~` means conflict, `N` is the set of labels in conflict, and `m` is the weight.

For `n = 4` and `n = 5` there is a factor `κ` such that always
`noConflict w G ≥ n! / n ^ n + κ * unionTerm w G`, with `κ = n ^ 3 (h - 1) n! / n ^ n` for the
`n`-th harmonic number `h`.

* `one_term_fails`: for every `n ≥ 10` this is false for some weights and conflicts.
* `one_term_fails_all`: for every `n ≥ 13` it is false for every factor `κ ≥ 0`.
-/

@[expose] public section

namespace OneTermCheck
open Finset

open scoped Classical in
/-- The probability that independent labels from the rows have no conflict. -/
noncomputable def noConflict {n : ℕ} {L : Fin n → Type} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩

open scoped Classical in
/-- The mean value of `1 - m(N(x) ∪ N(y))`, counted only if `x ~ y` and `x' ~ y`. -/
noncomputable def unionTerm {n : ℕ} {L : Fin n → Type} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  (∑ i, ∑ j with i ≠ j, ∑ x : L i, ∑ x' : L i, ∑ y : L j with
    G.Adj ⟨i, x⟩ ⟨j, y⟩ ∧ G.Adj ⟨i, x'⟩ ⟨j, y⟩, w ⟨i, x⟩ * w ⟨i, x'⟩ * w ⟨j, y⟩ *
      (1 - ∑ z with (z.1 ≠ i ∧ G.Adj ⟨i, x⟩ z) ∨ (z.1 ≠ j ∧ G.Adj ⟨j, y⟩ z), w z)) / (n * (n - 1))

private theorem of_violates {n : ℕ} {κ : ℝ}
    (h : ∃ (ι : Type) (_ : Fintype ι) (t : Fin n → ι → ℝ), OneTerm.Violates κ t) :
    ∃ (L : Fin n → Type) (_ : ∀ i, Fintype (L i)) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)),
      (∀ v, 0 ≤ w v) ∧ (∀ i, ∑ l, w ⟨i, l⟩ = 1) ∧
        noConflict w G < n.factorial / n ^ n + κ * unionTerm w G := by
  obtain ⟨ι, _, t, h0, h1, h⟩ := h
  refine ⟨fun _ ↦ ι, fun _ ↦ inferInstance, fun v ↦ t v.1 v.2, OneTerm.classes n ι,
    fun v ↦ h0 v.1 v.2, h1, ?_⟩
  rw [← OneTerm.prob_classes, ← OneTerm.term_classes] at h
  exact h

/-- **The one-term inequality fails from ten rows on.** -/
theorem one_term_fails (n : ℕ) (hn : 10 ≤ n) :
    ∃ (L : Fin n → Type) (_ : ∀ i, Fintype (L i)) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)),
      (∀ v, 0 ≤ w v) ∧ (∀ i, ∑ l, w ⟨i, l⟩ = 1) ∧
        noConflict w G < n.factorial / n ^ n +
          n ^ 3 * (harmonic n - 1) * n.factorial / n ^ n * unionTerm w G :=
  of_violates (OneTerm.exists_violates_harmonic hn)

/-- **From thirteen rows on it fails for every factor.** -/
theorem one_term_fails_all (n : ℕ) (hn : 13 ≤ n) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ (L : Fin n → Type) (_ : ∀ i, Fintype (L i)) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)),
      (∀ v, 0 ≤ w v) ∧ (∀ i, ∑ l, w ⟨i, l⟩ = 1) ∧
        noConflict w G < n.factorial / n ^ n + κ * unionTerm w G :=
  of_violates (OneTerm.exists_violates hn hκ)

end OneTermCheck

#print axioms OneTermCheck.one_term_fails
#print axioms OneTermCheck.one_term_fails_all
