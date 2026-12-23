module

public import ClearRows.Certificates.Checker
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The goals of the certificates for the inequality (D)

This file has only definitions. The meaning is proved in `ClearRows.Flow.Certificate`.
-/

@[expose] public section

namespace ClearRows.Flow

/-- All parts of a list. -/
def subsets : List Pair → List (List Pair)
  | [] => [[]]
  | e :: L => subsets L ++ (subsets L).map (e :: ·)

/-- The coefficient of the products of `j` conflicts in `goalPoly`. -/
def goalCoeff (n N k j : Nat) : Int :=
  (bif Nat.beq (Nat.mod j 2) 0 then -1 else 1) *
    ((4 * j * (j - 1) - 4 * (n - 1) * j) * Nat.choose (N + 1 - j) k +
      (4 * (n - 1) * j - 4 * j * (j - 1) - 2 * j - n * (n - 1)) * Nat.choose (N - j) k)

/-- The number `k` of the polynomials whose means have to be nonnegative: minus the left side of (D)
is the mean of `∑ k, t ^ k * (1 - t) ^ (N - k) * goalPoly n N k`, where `N` is the number of pairs
of rows. -/
def goalPoly (n N k : Nat) : Poly := (subsets (edges n)).map fun S ↦ (goalCoeff n N k S.length, S)

end ClearRows.Flow
