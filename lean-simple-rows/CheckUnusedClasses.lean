module

public import UnusedClasses.Count

/-!
# Four classes of systems with many independent transversals

The rows are the elements of a finite type `R`, and row `r` has the labels `L r`. One label is
chosen in every row. Two labels of different rows are in conflict if they are adjacent in a graph
`G`; edges inside a row play no role. Every row has `2 * d` labels, and every label has at most `d`
conflicts. The number of rows is `n = Fintype.card R`. The statements use Mathlib only.
-/

@[expose] public section

namespace CheckUnusedClasses

open Finset
open scoped Classical

section Graphs

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The choices of one label in every row without conflicts. -/
noncomputable def transversals (G : SimpleGraph (Σ r, L r)) : Finset (∀ r, L r) :=
  {x | ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- **Labels without conflicts.** If at least `d / 2` labels of every row have no conflicts, then
there are at least `(6 * d / 5) ^ n` transversals. -/
theorem free_labels [Nonempty R] {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (free : ∀ r, d ≤ 2 * #{a : L r | ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u}) :
    (6 * d) ^ Fintype.card R ≤ 5 ^ Fintype.card R * #(transversals G) :=
  UnusedClasses.free_labels_graph rows degree free

/-- **Nested neighbourhoods.** In every row, of any two labels one has all conflicts of the other.
Then there are at least `(√2 * d) ^ n` transversals. -/
theorem nested [Nonempty R] {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (nested : ∀ r, ∀ a b : L r,
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 ^ Fintype.card R * d ^ (2 * Fintype.card R) ≤ #(transversals G) ^ 2 :=
  UnusedClasses.nested_graph rows degree nested

/-- **Single labels.** Every row except `o` and `o'` consists of two halves of `d` labels, `A r` and
its complement, with nested neighbourhoods in each half. Then every label of row `o` is in at least
`d ^ (n - 1)` transversals. (`o' = o` is allowed.) -/
theorem single_label {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (o o' : R) (A : ∀ r, Finset (L r))
    (half : ∀ r, r ≠ o → r ≠ o' → #(A r) = d)
    (nested : ∀ r, r ≠ o → r ≠ o' → ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) (a : L o) :
    d ^ (Fintype.card R - 1) ≤ #{x ∈ transversals G | x o = a} :=
  UnusedClasses.rooted_graph rows degree o o' A half nested a

end Graphs

section AtMostSeven

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- The same condition as in `free_labels` gives the bound of the main conjecture. -/
theorem free_labels_two_mul {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (free : ∀ r, d ≤ 2 * #{a : L r | ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  UnusedClasses.two_mul_le_of_free_labels rows degree free

/-- **Simple rows.** All rows except the at most seven rows in `K` are of one of three kinds:
two halves of `d` labels with nested neighbourhoods; conflicts with at most one other row; conflicts
with at most two other rows, at most `d ^ 2` with each. Then there are at least `2 * d ^ n`
transversals. -/
theorem simple_rows {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (K : Finset R) (few : #K ≤ 7)
    (simple : ∀ r ∉ K,
      (∃ A : Finset (L r), #A = d ∧ ∀ a b : L r, (a ∈ A ↔ b ∈ A) →
        {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
          {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) ∨
      (∃ s, ∀ (a : L r) u, u.1 ≠ r → G.Adj ⟨r, a⟩ u → u.1 = s) ∨
      ∃ s s', s ≠ s' ∧ (∀ (a : L r) u, u.1 ≠ r → G.Adj ⟨r, a⟩ u → u.1 = s ∨ u.1 = s') ∧
        #{p : L r × L s | G.Adj ⟨r, p.1⟩ ⟨s, p.2⟩} ≤ d ^ 2 ∧
        #{p : L r × L s' | G.Adj ⟨r, p.1⟩ ⟨s', p.2⟩} ≤ d ^ 2) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  UnusedClasses.simple_graph rows degree K few simple

end AtMostSeven

/-! ### Masses and strengths

`m v` is the mass of the label `v`, with sum `2` in every row, and `t u v` is the strength of the
conflict between `u` and `v`. The rows are ordered only to count every pair of rows once. -/

section Masses

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The weighted number of choices. -/
def total (m : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) : ℝ :=
  ∑ x : ∀ r, L r, (∏ i, m ⟨i, x i⟩) * ∏ i, ∏ j with i < j, (1 - t ⟨i, x i⟩ ⟨j, x j⟩)

variable {m : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ}

/-- Labels without conflicts of mass at least `1 / 2` in every row. -/
theorem free_labels_masses (mass_nonneg : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (symm : ∀ u v, t u v = t v u) (nonneg : ∀ u v, 0 ≤ t u v) (le_one : ∀ u v, t u v ≤ 1)
    (row : ∀ u v, u.1 = v.1 → t u v = 0) (load : ∀ u, ∑ v, m v * t u v ≤ 1)
    (free : ∀ r, 1 / 2 ≤ ∑ a with ∀ v, t ⟨r, a⟩ v = 0, m ⟨r, a⟩) :
    (6 / 5 : ℝ) ^ Fintype.card R ≤ total m t :=
  UnusedClasses.free_labels_masses mass_nonneg mass
    (UnusedClasses.fractional_masses symm nonneg le_one row load) free

/-- Nested conflicts in every row: the count is at least `2 ^ (n - e / 2)`, where `e` is the mass of
all conflicts. -/
theorem nested_masses (mass_nonneg : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (symm : ∀ u v, t u v = t v u) (nonneg : ∀ u v, 0 ≤ t u v) (le_one : ∀ u v, t u v ≤ 1)
    (row : ∀ u v, u.1 = v.1 → t u v = 0) (load : ∀ u, ∑ v, m v * t u v ≤ 1)
    (nested : ∀ r, ∀ a b : L r, (∀ v, t ⟨r, a⟩ v ≤ t ⟨r, b⟩ v) ∨ ∀ v, t ⟨r, b⟩ v ≤ t ⟨r, a⟩ v) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) -
      (∑ i, ∑ j with i < j, ∑ a, ∑ b, m ⟨i, a⟩ * m ⟨j, b⟩ * t ⟨i, a⟩ ⟨j, b⟩) / 2) ≤ total m t :=
  UnusedClasses.nested_masses mass_nonneg mass
    (UnusedClasses.fractional_masses symm nonneg le_one row load) nested

end Masses

end CheckUnusedClasses

#print axioms CheckUnusedClasses.free_labels
#print axioms CheckUnusedClasses.nested
#print axioms CheckUnusedClasses.single_label
#print axioms CheckUnusedClasses.free_labels_two_mul
#print axioms CheckUnusedClasses.simple_rows
#print axioms CheckUnusedClasses.free_labels_masses
#print axioms CheckUnusedClasses.nested_masses
