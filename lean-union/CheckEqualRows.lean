module

public import EqualRows

/-!
# The verified statements, from Mathlib definitions only

`V` is a finite set of labels with a graph `G`. Consider `n` rows that are copies of `V`. Labels in
different rows are in conflict if they are copies of the same label or of adjacent labels.

* `equal_rows`: if every label is adjacent to at most `r / n - 1` others, where `r` is the number of
  labels, then at least `r ^ n * n! / n ^ n` of the `r ^ n` choices of one label from every row have
  no conflict.
* `equal_rows_weighted`: the same for weights `q` of sum `1`: independent choices have no conflict
  with probability at least `n! / n ^ n`.
* `capacity`: the bound for all weights `w`, with sets of labels in place of rows.
* `entropy`: the equivalent statement about a random independent set.
* `equal_rows_entropy`: the entropy form of the conjecture for equal rows.
* `two_rows`: the entropy form of the conjecture for two rows, with a bound for the second moment.
* `two_rows_sharp`: the constant `log 2` in `two_rows` is best possible.
-/

@[expose] public section

namespace EqualRowsCheck
open Finset Real

open scoped Classical in
/-- **Equal rows, counting form.** -/
theorem equal_rows {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (light : ∀ x, n * (1 + #{y | G.Adj x y}) ≤ Fintype.card V) :
    Fintype.card V ^ n * n.factorial ≤
      n ^ n * #{f : Fin n → V | ∀ i j, i ≠ j → f i ≠ f j ∧ ¬G.Adj (f i) (f j)} := by
  have h := EqualRows.card_pow_mul_factorial_le G n light
  unfold EqualRows.NoConflict at h
  convert h

open scoped Classical in
/-- **Equal rows, weighted form.** -/
theorem equal_rows_weighted {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) (q : V → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (total : ∑ x, q x = 1)
    (light : ∀ x, n * (q x + ∑ y with G.Adj x y, q y) ≤ 1) :
    (n.factorial : ℝ) / n ^ n ≤
      ∑ f : Fin n → V with ∀ i j, i ≠ j → f i ≠ f j ∧ ¬G.Adj (f i) (f j), ∏ i, q (f i) := by
  have h := EqualRows.factorial_div_le nonneg total light
  unfold EqualRows.NoConflict at h
  convert h

open scoped Classical in
/-- **Capacity form of the greedy bound.** The weights `q` have integer total `n`, and every vertex
together with its neighbours has weight at most `1`. The right side is the weighted number of
independent sets of size `n`. A factor with `q x = 0` is `1`. -/
theorem capacity {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) (q w : V → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : ∀ x, q x + ∑ y with G.Adj x y, q y ≤ 1) (hw : ∀ x, 0 ≤ w x) :
    ∏ x, (w x / q x) ^ q x ≤ ∑ S : Finset V with G.IsNIndepSet n S, ∏ x ∈ S, w x :=
  EqualRows.prod_div_rpow_le_indepSum nonneg total light hw

open scoped Classical in
/-- **Entropy form of the greedy bound.** There is a probability distribution `μ` on the independent
sets of size `n` that contains every `x` with probability `q x` and has entropy at least
`∑ q x log (1 / q x)`. -/
theorem entropy {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) (q : V → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : ∀ x, q x + ∑ y with G.Adj x y, q y ≤ 1) :
    ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ (∀ S, ¬G.IsNIndepSet n S → μ S = 0) ∧ ∑ S, μ S = 1 ∧
      (∀ x, ∑ S with x ∈ S, μ S = q x) ∧
      ∑ x, q x * log (1 / q x) ≤ ∑ S, μ S * log (1 / μ S) := by
  obtain ⟨μ, ⟨h0, supp, h1, ent⟩, marginal⟩ := EqualRows.exists_law nonneg total light
  refine ⟨μ, h0, supp, h1, marginal, ?_⟩
  simpa only [negMulLog, one_div, log_inv, mul_neg, neg_mul] using ent

open scoped Classical in
/-- **Entropy form for equal rows.** There is a probability distribution `ν` on the choices without
conflict that chooses every label in every row with its probability `q x`, and whose relative
entropy with respect to independent choices is at most `log (n ^ n / n!)`. -/
theorem equal_rows_entropy {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) (q : V → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (total : ∑ x, q x = 1)
    (light : ∀ x, n * (q x + ∑ y with G.Adj x y, q y) ≤ 1) :
    ∃ ν : (Fin n → V) → ℝ, (∀ f, 0 ≤ ν f) ∧
      (∀ f, ¬(∀ i j, i ≠ j → f i ≠ f j ∧ ¬G.Adj (f i) (f j)) → ν f = 0) ∧ ∑ f, ν f = 1 ∧
      (∀ i x, ∑ f with f i = x, ν f = q x) ∧
      ∑ f, ν f * log (ν f / ∏ i, q (f i)) ≤ log (n ^ n / n.factorial) :=
  EqualRows.exists_row_law nonneg total light

open scoped Classical in
/-- **Two rows.** The rows are `α` and `β`, with weights `a` and `b`, and `R x y` means that `x` and
`y` are in conflict. The labels in conflict with `x` lie in `β` and those in conflict with `y` lie
in `α`, so the weight of their union is the sum in `union`. There is a density `ρ` with respect to
independent choices that vanishes on the conflicts, gives every label its prescribed probability,
has second moment at most `2`, and so relative entropy at most `log 2`. -/
theorem two_rows {α β : Type*} [Fintype α] [Fintype β] (a : α → ℝ) (b : β → ℝ) (R : α → β → Prop)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (sa : ∑ x, a x = 1) (sb : ∑ y, b y = 1)
    (union : ∀ x y, R x y → ∑ y' with R x y', b y' + ∑ x' with R x' y, a x' ≤ 1) :
    ∃ ρ : α → β → ℝ, (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, R x y → ρ x y = 0) ∧
      (∀ x, ∑ y, b y * ρ x y = 1) ∧ (∀ y, ∑ x, a x * ρ x y = 1) ∧
      ∑ x, ∑ y, a x * b y * ρ x y ^ 2 ≤ 2 ∧
      ∑ x, ∑ y, a x * b y * (ρ x y * log (ρ x y)) ≤ log 2 := by
  obtain ⟨ρ, hρ, h0⟩ := EqualRows.exists_conflict_free_density ha hb sa sb union
  exact ⟨ρ, hρ.1, h0, hρ.2.1, hρ.2.2.1, hρ.2.2.2, EqualRows.relative_entropy_le ha hb sa hρ⟩

/-- Let each row have two labels of weight `1 / 2`, with conflicts between equal labels. Then every
density as in `two_rows` has relative entropy exactly `log 2`. -/
theorem two_rows_sharp (ρ : Bool → Bool → ℝ) (conflict : ∀ x, ρ x x = 0)
    (row : ∀ x, ∑ y, 1 / 2 * ρ x y = 1) :
    ∑ x, ∑ y, 1 / 2 * (1 / 2) * (ρ x y * log (ρ x y)) = log 2 :=
  EqualRows.relative_entropy_eq_log_two conflict row

end EqualRowsCheck

#print axioms EqualRowsCheck.equal_rows
#print axioms EqualRowsCheck.equal_rows_weighted
#print axioms EqualRowsCheck.capacity
#print axioms EqualRowsCheck.entropy
#print axioms EqualRowsCheck.equal_rows_entropy
#print axioms EqualRowsCheck.two_rows
#print axioms EqualRowsCheck.two_rows_sharp
