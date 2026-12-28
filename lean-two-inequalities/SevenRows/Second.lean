module

public import SevenRows.Data.W0111111
public import SevenRows.Data.W1000000
public import SevenRows.Data.W1110000
public import SevenRows.Data.W4100000
public import SevenRows.Data.W4111110
import SevenRows.Sorting

/-!
# The second inequality for seven rows
-/

@[expose] public section

open Finset
open scoped Classical

/-- **The second inequality holds for every system with seven rows.** -/
theorem seven_rows_reciprocal {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (sys : IsSystem G m)
    (hc : Fintype.card R = 7) :
    (∀ r, 0 < count G m 0 (univ.erase r)) ∧ ∑ r, 1 / count G m 0 (univ.erase r) ≤ 1 :=
  SevenRows.second_of_bounds hc (fun r ↦ count G m 0 (univ.erase r))
    (SevenRows.w1000000_le sys) (SevenRows.w4100000_le sys) (SevenRows.w1110000_le sys)
    (SevenRows.w0111111_le sys) (SevenRows.w4111110_le sys)

#print axioms seven_rows_reciprocal
