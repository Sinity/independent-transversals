module

public import ClearRows.Certificates.Checker

/-!
# The goal of the certificates for sets of rows

This file has only definitions. The meaning is proved in `ClearRows.Sets.Certificate`.
-/

@[expose] public section

namespace ClearRows.Sets

/-- The sets of `m` rows, as lists. -/
def rowSets : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, m + 1 => rowSets n (m + 1) ++ (rowSets n m).map (n :: ·)

/-- The pair has the first label of a row in `S`. -/
def touches (S : List Nat) (e : Pair) : Bool :=
  S.any fun r ↦ Nat.beq e.1 (2 * r) || Nat.beq e.2 (2 * r)

/-- The polynomial whose mean has to be nonnegative. For each set of `m` rows it has `2 ^ m` times
the indicator that all these rows are clear, minus one. -/
def goalPoly (n m : Nat) : Poly :=
  (rowSets n m).flatMap fun S ↦
    (-1, []) :: Poly.smul (2 ^ m : Nat) (Poly.pattern [] ((edges n).filter (touches S)))

end ClearRows.Sets
