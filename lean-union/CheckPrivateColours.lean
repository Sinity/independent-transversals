module

public import Gurvits.Equality
public import PrivateColours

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

@[expose] public section

namespace PrivateColoursCheck

open Finset

theorem van_der_waerden_eq_iff {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A ∈ doublyStochastic ℝ I) :
    A.permanent = ((Fintype.card I).factorial : ℝ) / (Fintype.card I : ℝ) ^ Fintype.card I ↔
      ∀ i j, A i j = 1 / Fintype.card I :=
  Gurvits.permanent_eq_iff hA

open scoped Classical

theorem private_set {I V : Type*} [Fintype I] [Fintype V] (a : I → V → ℝ)
    (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1) (C : Finset V)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ((Fintype.card I).descFactorial #C : ℝ) *
        (Fintype.card I - #C : ℕ) ^ (Fintype.card I - #C) / Fintype.card I ^ Fintype.card I ≤
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) :=
  PrivateColours.private_set_le a nonneg row C column

theorem private_set_eq_iff {I V : Type*} [Fintype I] [Fintype V] (a : I → V → ℝ)
    (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1) (C : Finset V)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) =
        ((Fintype.card I).descFactorial #C : ℝ) *
          (Fintype.card I - #C : ℕ) ^ (Fintype.card I - #C) / Fintype.card I ^ Fintype.card I ↔
      ∀ i, ∀ c ∈ C, a i c = 1 / Fintype.card I :=
  PrivateColours.private_set_eq_iff nonneg row column

theorem private_rows {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I)
    (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * (((Fintype.card I).descFactorial m : ℝ) *
        (Fintype.card I - m : ℕ) ^ (Fintype.card I - m) / Fintype.card I ^ Fintype.card I) ≤
      ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) :=
  PrivateColours.private_rows_le hA m

theorem private_rows_eq_iff {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A ∈ doublyStochastic ℝ I) {m : ℕ} (h0 : 1 ≤ m) (hm : m ≤ Fintype.card I) :
    ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
        ((Fintype.card I).choose m : ℝ) * (((Fintype.card I).descFactorial m : ℝ) *
          (Fintype.card I - m : ℕ) ^ (Fintype.card I - m) / Fintype.card I ^ Fintype.card I) ↔
      ∀ i j, A i j = 1 / Fintype.card I :=
  PrivateColours.private_rows_eq_iff hA h0 hm

end PrivateColoursCheck

#print axioms PrivateColoursCheck.van_der_waerden_eq_iff
#print axioms PrivateColoursCheck.private_set
#print axioms PrivateColoursCheck.private_set_eq_iff
#print axioms PrivateColoursCheck.private_rows
#print axioms PrivateColoursCheck.private_rows_eq_iff
