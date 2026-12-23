module

public import FreeSets.Pattern
import Mathlib.Tactic.Linarith

/-!
# The identity for three labels without conflict

The fourth label is in the row of the first one, and it counts for `1`.
-/

@[expose] public section

namespace FreeSets.Pattern

/-- `1` if the first three labels are in different rows and without conflict. -/
def free3 (p : Pattern) : ℤ :=
  (1 - p.s01 - p.e01) * ((1 - p.s02 - p.e02) * (1 - p.s12 - p.e12))

/-- The terms for three labels without the slack terms. -/
def counts3 (p : Pattern) : ℤ :=
  p.s01 - 2 * (p.s01 * p.s02) - p.s01 * p.s23 + 2 * (p.s01 * p.s02 * p.s03) +
    p.e01 * (-2 * p.s02 - p.s23 + 2 * (p.s02 * p.s03) + 2 * (p.s02 * p.s13) +
      p.e02 * (2 * p.s03 + 2 * p.s13))

/-- The slack terms for three labels. -/
def slack3 (p : Pattern) : ℤ :=
  2 * (p.e01 * (p.s02 - p.e02 - p.e12 + p.e02 * p.e12) * p.s03) +
    p.e01 * p.e12 * (1 - p.s02 - p.e02) * (2 * p.s03 + p.s13)

theorem parts3_check :
    (all fun p ↦ sym4 (fun p ↦ counts3 p + (slack3 p + -1 * (free3 p * p.s03))) p == 0) = true := by
  decide +kernel

end FreeSets.Pattern

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] (S : System I L)

/-- The identity for three labels. -/
theorem sum4_free3 : S.sum4 (fun p ↦ p.free3 * p.s03) =
    S.sum4 Pattern.counts3 + S.sum4 Pattern.slack3 := by
  have h := S.sum4_eq_zero Pattern.parts3_check
  simp only [sum4_add, sum4_mul] at h
  push_cast at h
  linarith

end FreeSets.System
