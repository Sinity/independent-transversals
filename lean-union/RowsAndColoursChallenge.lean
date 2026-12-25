module

public import Mathlib

/-!
The statements of `CheckFreeSets`, `CheckPrivateColours`, `CheckFewHeavy` and `CheckClearRows` without
proofs, for Comparator. Each part starts with the description from its file.
-/

@[expose] public section

/-!
# The verified statements on sets of three and four rows, from Mathlib definitions only

The rows are the elements of `I`, and `μ i v` is the probability of the label `v` in the row `i`.
Conflicts are the edges of the graph `G` on the pairs `(i, v)`, and they are between different rows.
The assumption `union` says: for every conflict `p q`, the labels in conflict with `p` or with `q`
have total weight at most `1`. A choice `x` takes one label from each row, independently, and
`freeSets G k x` is the number of sets of `k` rows without a conflict inside the set.

* `free_four_le`: for `n ≥ 5` rows, the mean of `freeSets G 4` is at least
  `n.choose 4 * (1 - 1 / n) * (1 - 2 / n) * (1 - 3 / n)`.
* `free_three_le`: for `n ≥ 4` rows, the mean of `freeSets G 3` is at least
  `n.choose 3 * (1 - 1 / n) * (1 - 2 / n)`.
* `free_four_eq_iff`, `free_three_eq_iff`: equality holds if and only if there are `n` equal
  classes.
-/

namespace FreeSetsCheck

open Finset

open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The number of sets of `k` rows without a conflict inside the set. -/
noncomputable def freeSets (G : SimpleGraph (I × V)) (k : ℕ) (x : I → V) : ℕ :=
  #{T ∈ powersetCard k univ | ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j)}

/-- There are `n` equal classes: every label of positive weight is in conflict with weight `1 / n`
in each other row, and conflict is transitive between labels of positive weight in different
rows. -/
def EqualClasses (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : Prop :=
  (∀ i j, i ≠ j → ∀ a, 0 < μ i a → ∑ b with G.Adj (i, a) (j, b), μ j b = 1 / Fintype.card I) ∧
  ∀ i j k a b c, j ≠ k → 0 < μ i a → 0 < μ j b → 0 < μ k c →
    G.Adj (i, a) (j, b) → G.Adj (i, a) (k, c) → G.Adj (j, b) (k, c)

variable (μ : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
  (G : SimpleGraph (I × V)) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
  (union : ∀ p q, G.Adj p q → ∑ r with G.Adj p r ∨ G.Adj q r, μ r.1 r.2 ≤ 1)

include nonneg sum_one row_ne union in
/-- **The bound for four rows.** -/
theorem free_four_le (hn : 5 ≤ Fintype.card I) :
    ((Fintype.card I).choose 4 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) *
      (1 - 3 / Fintype.card I)) ≤ ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 4 x : ℝ) := by
  sorry

include nonneg sum_one row_ne union in
/-- **Equality for four rows.** -/
theorem free_four_eq_iff (hn : 5 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 4 x : ℝ) = ((Fintype.card I).choose 4 : ℝ) *
      ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) * (1 - 3 / Fintype.card I)) ↔
    EqualClasses μ G := by
  sorry

include nonneg sum_one row_ne union in
/-- **The bound for three rows.** -/
theorem free_three_le (hn : 4 ≤ Fintype.card I) :
    ((Fintype.card I).choose 3 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I)) ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 3 x : ℝ) := by
  sorry

include nonneg sum_one row_ne union in
/-- **Equality for three rows.** -/
theorem free_three_eq_iff (hn : 4 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 3 x : ℝ) =
      ((Fintype.card I).choose 3 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I)) ↔
    EqualClasses μ G := by
  sorry

end FreeSetsCheck

/-!
# The verified statements on private colours, from Mathlib definitions only

`van_der_waerden_eq_iff`: a doubly stochastic matrix of order `n` has permanent `n! / n ^ n` if and
only if all its entries are `1 / n`. This is the least possible value (see `CheckPieces`).

In the other statements there are `n` rows, and the row `i` chooses the colour `v` with probability
`a i v`, independently of the other rows. `private_set_eq_iff` is about a set `C` of colours that
each have total probability `1`: the probability that each of them is chosen by exactly one row is
at least the value for the matrix with all entries `1 / n` (`private_set`), and equality holds if
and only if `a i c = 1 / n` for all rows `i` and all `c` in `C`. In `private_rows_eq_iff` the matrix
is doubly stochastic, a row is private if no other row has its colour, and the mean number of sets
of `m` private rows is compared with its least value (`private_rows`).
-/

namespace PrivateColoursCheck

open Finset

theorem van_der_waerden_eq_iff {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A ∈ doublyStochastic ℝ I) :
    A.permanent = ((Fintype.card I).factorial : ℝ) / (Fintype.card I : ℝ) ^ Fintype.card I ↔
      ∀ i j, A i j = 1 / Fintype.card I := by
  sorry

open scoped Classical

theorem private_set {I V : Type*} [Fintype I] [Fintype V] (a : I → V → ℝ)
    (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1) (C : Finset V)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ((Fintype.card I).descFactorial #C : ℝ) *
        (Fintype.card I - #C : ℕ) ^ (Fintype.card I - #C) / Fintype.card I ^ Fintype.card I ≤
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) := by
  sorry

theorem private_set_eq_iff {I V : Type*} [Fintype I] [Fintype V] (a : I → V → ℝ)
    (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1) (C : Finset V)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) =
        ((Fintype.card I).descFactorial #C : ℝ) *
          (Fintype.card I - #C : ℕ) ^ (Fintype.card I - #C) / Fintype.card I ^ Fintype.card I ↔
      ∀ i, ∀ c ∈ C, a i c = 1 / Fintype.card I := by
  sorry

theorem private_rows {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I)
    (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * (((Fintype.card I).descFactorial m : ℝ) *
        (Fintype.card I - m : ℕ) ^ (Fintype.card I - m) / Fintype.card I ^ Fintype.card I) ≤
      ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) := by
  sorry

theorem private_rows_eq_iff {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A ∈ doublyStochastic ℝ I) {m : ℕ} (h0 : 1 ≤ m) (hm : m ≤ Fintype.card I) :
    ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
        ((Fintype.card I).choose m : ℝ) * (((Fintype.card I).descFactorial m : ℝ) *
          (Fintype.card I - m : ℕ) ^ (Fintype.card I - m) / Fintype.card I ^ Fintype.card I) ↔
      ∀ i j, A i j = 1 / Fintype.card I := by
  sorry

end PrivateColoursCheck

/-!
# The verified statements on few heavy labels, from Mathlib definitions only

`R` is the finite set of rows and `n = Fintype.card R`. Every row `s` has a set `L s` of `r` labels,
and `G` is a graph on all labels. The conflicts of a label are its neighbours in the other rows;
edges inside a row play no role. An independent transversal is a choice `x` of one label from each
row with no edge between two chosen labels. The union condition holds: if two labels are in
conflict, then at most `r` labels are in conflict with one of them or with both.

A label is heavy if it has more than `(1 - c) r` conflicts, where `0 < c ≤ 1`. The heavy labels can
be in any rows.

* `few_heavy`: if at most `h r` labels are heavy, then with `L = log (1 / c)` there are at least
  `(c r / (50 (7 + 2 L))) ^ n * (10 ^ 5 n ^ 2 (1 + log n)) ^ (-(5 h / (2 c) + 2))` independent
  transversals.
* `few_heavy_exponential`: for fixed `c` and `η` there is a `c' > 0` such that there are at least
  `(c' r) ^ n` independent transversals if at most `η n r / (1 + log n)` labels are heavy.
-/

theorem few_heavy {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)]
    {r : ℕ} (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {h : ℝ}
    (heavy : ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤ h * r) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ Fintype.card R *
      (10 ^ 5 * Fintype.card R ^ 2 * (1 + Real.log (Fintype.card R))) ^ (-(5 * h / (2 * c) + 2)) ≤
      ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) := by
  sorry

theorem few_heavy_exponential {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)] {r : ℕ},
      (∀ s, Nat.card (L s) = r) → ∀ G : SimpleGraph (Σ s, L s),
      (∀ u v, u.1 ≠ v.1 → G.Adj u v →
        {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r) →
      ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤
        η * Fintype.card R * r / (1 + Real.log (Fintype.card R)) →
      (c' * r) ^ Fintype.card R ≤
        ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) := by
  sorry

/-!
# The verified statements on rows without a conflict, from Mathlib definitions only

The rows are the elements of `I`, and `μ i v` is the probability of the label `v` in the row `i`.
Conflicts are the edges of the graph `G` on the pairs `(i, v)`, and they are between different rows.
The assumption `union` says: for every conflict `p q`, the labels in conflict with `p` or with `q`
have total weight at most `1`. A choice `x` takes one label from each row, independently, and
`clearRows G x` is the number of rows whose label is in conflict with no other chosen label.

* `clear_rows_le`: for `n ≥ 2` rows, the mean of `clearRows G` is at least
  `n * (1 - 1 / n) ^ (n - 1)`.
* `clear_rows_eq_iff`: equality holds if and only if there are `n` equal classes. For `n = 2` the
  condition `EqualClasses` only says that every label is in conflict with weight `1 / 2` in the
  other row.
-/

namespace ClearRowsCheck

open Finset

open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The number of rows whose label is in conflict with no other chosen label. -/
noncomputable def clearRows (G : SimpleGraph (I × V)) (x : I → V) : ℕ :=
  #{i | ∀ j, ¬ G.Adj (i, x i) (j, x j)}

/-- There are `n` equal classes: every label of positive weight is in conflict with weight `1 / n`
in each other row, and conflict is transitive between labels of positive weight in different
rows. -/
def EqualClasses (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : Prop :=
  (∀ i j, i ≠ j → ∀ a, 0 < μ i a → ∑ b with G.Adj (i, a) (j, b), μ j b = 1 / Fintype.card I) ∧
  ∀ i j k a b c, j ≠ k → 0 < μ i a → 0 < μ j b → 0 < μ k c →
    G.Adj (i, a) (j, b) → G.Adj (i, a) (k, c) → G.Adj (j, b) (k, c)

variable (μ : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
  (G : SimpleGraph (I × V)) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
  (union : ∀ p q, G.Adj p q → ∑ r with G.Adj p r ∨ G.Adj q r, μ r.1 r.2 ≤ 1)

include nonneg sum_one row_ne union in
/-- **The bound.** -/
theorem clear_rows_le (hn : 2 ≤ Fintype.card I) :
    Fintype.card I * (1 - 1 / Fintype.card I : ℝ) ^ (Fintype.card I - 1) ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * (clearRows G x : ℝ) := by
  sorry

include nonneg sum_one row_ne union in
/-- **Equality.** -/
theorem clear_rows_eq_iff (hn : 2 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (clearRows G x : ℝ) =
      Fintype.card I * (1 - 1 / Fintype.card I : ℝ) ^ (Fintype.card I - 1) ↔
    EqualClasses μ G := by
  sorry

end ClearRowsCheck
