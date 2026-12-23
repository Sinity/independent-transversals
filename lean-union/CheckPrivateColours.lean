module

public import PrivateColours

/-!
# The verified statements on private colours, from Mathlib definitions only

There are `n` rows, and the row `i` chooses the colour `c` with probability `A i c`, independently
of the other rows. The matrix `A` is doubly stochastic. A row is private if no other row has its
colour.
`private_rows` bounds the mean number of sets of `m` private rows from below by the value for the
matrix with all entries `1 / n`. `private_set` is the bound for one set `C` of `m` colours, for any
number of colours, if each colour of `C` has total probability `1`.
-/

@[expose] public section

namespace PrivateColoursCheck

open Finset
open scoped Classical

theorem private_set {I V : Type*} [Fintype I] [Fintype V] (a : I → V → ℝ)
    (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1) (C : Finset V)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ((Fintype.card I).descFactorial #C : ℝ) *
        (Fintype.card I - #C : ℕ) ^ (Fintype.card I - #C) / Fintype.card I ^ Fintype.card I ≤
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) :=
  PrivateColours.private_set_le a nonneg row C column

theorem private_rows {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I)
    (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * (((Fintype.card I).descFactorial m : ℝ) *
        (Fintype.card I - m : ℕ) ^ (Fintype.card I - m) / Fintype.card I ^ Fintype.card I) ≤
      ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) :=
  PrivateColours.private_rows_le hA m

end PrivateColoursCheck

#print axioms PrivateColoursCheck.private_set
#print axioms PrivateColoursCheck.private_rows
