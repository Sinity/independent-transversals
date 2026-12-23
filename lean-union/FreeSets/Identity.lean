module

public import FreeSets.Pattern
import Mathlib.Tactic.Linarith

/-!
# The identity for four labels without conflict

`parts` collects all terms of the identity. Its sum over the orders of the labels is zero for every
possible pattern, and this is checked in the kernel.
-/

@[expose] public section

namespace FreeSets.Pattern

/-- `1` if the four labels are in different rows and without conflict. -/
def free4 (p : Pattern) : ℤ :=
  (1 - p.s01 - p.e01) * ((1 - p.s02 - p.e02) * ((1 - p.s12 - p.e12) *
    ((1 - p.s03 - p.e03) * ((1 - p.s13 - p.e13) * (1 - p.s23 - p.e23)))))

/-- The terms with the numbers of rows and conflicts only. -/
def counts (p : Pattern) : ℤ :=
  1 - 6 * p.s01 + 8 * (p.s01 * p.s02) + 3 * (p.s01 * p.s23) - 6 * (p.s01 * p.s02 * p.s03) +
    p.e01 * (-6 + 16 * p.s02 + 6 * p.s23 - 9 * (p.s02 * p.s03) - 12 * (p.s02 * p.s13))

/-- The terms with two and three conflicts at one label. -/
def stars (p : Pattern) : ℤ :=
  p.e01 * p.e02 * (16 - 15 * p.s03 - 15 * p.s13 - 15 * p.e03 + 15 * (p.e03 * p.s23))

/-- The terms with two disjoint conflicts, and with conflicts at both ends of a conflict. -/
def pairs (p : Pattern) : ℤ :=
  p.e01 * p.e23 * (3 - 12 * p.s02 + 6 * (p.s02 * p.s13)) + 3 * (p.e01 * p.e02 * p.e13 * p.s23)

/-- The terms with the slack of the union condition for the conflict of the first two labels. -/
def slack (p : Pattern) : ℤ :=
  p.e01 * (p.s02 - p.e02 - p.e12 + p.e02 * p.e12) *
    (8 - 15 * p.s03 - 9 * p.e03 + 9 * (p.e03 * p.s13))

/-- The terms with two labels without conflict that have a common neighbour. -/
def open3 (p : Pattern) : ℤ :=
  p.e01 * p.e12 * (1 - p.s02 - p.e02) * (9 - 18 * p.s03 - 15 * p.e03)

/-- Terms that are never negative. -/
def rest (p : Pattern) : ℤ :=
  p.e01 * p.e03 * (p.e02 * (1 - p.s12 - p.e12) * (3 + 6 * p.s13) +
    6 * (p.e12 * (1 - p.s02 - p.e02) * p.s13)) +
  3 * (p.e01 * p.e02 * p.e13 * p.s23 * (1 - p.e03)) +
  (1 - p.s01 - p.e01) * ((1 - p.s02 - p.e02) * ((1 - p.s12 - p.e12) *
    ((1 - p.s03) * ((1 - p.s13) * ((1 - p.s23) *
      (p.e03 * p.e13 + p.e03 * p.e23 + p.e13 * p.e23 - p.e03 * p.e13 * p.e23))))))

/-- All terms. -/
def parts (p : Pattern) : ℤ :=
  counts p + (stars p + (pairs p + (slack p + (open3 p + (rest p + -1 * free4 p)))))

theorem parts_check : (all fun p ↦ sym4 parts p == 0) = true := by
  have h00 : allWith (fun p ↦ sym4 parts p == 0) 0 0 = true := by decide +kernel
  have h01 : allWith (fun p ↦ sym4 parts p == 0) 0 1 = true := by decide +kernel
  have h10 : allWith (fun p ↦ sym4 parts p == 0) 1 0 = true := by decide +kernel
  have h11 : allWith (fun p ↦ sym4 parts p == 0) 1 1 = true := by decide +kernel
  simp only [all, bits, h00, h01, h10, h11, Bool.and_self]

theorem rest_check : (all fun p ↦ decide (0 ≤ rest p)) = true := by
  decide +kernel

end FreeSets.Pattern

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] (S : System I L)

/-- **The identity.** -/
theorem sum4_free4 : S.sum4 Pattern.free4 = S.sum4 Pattern.counts + S.sum4 Pattern.stars +
    S.sum4 Pattern.pairs + S.sum4 Pattern.slack + S.sum4 Pattern.open3 + S.sum4 Pattern.rest := by
  have h := S.sum4_eq_zero Pattern.parts_check
  unfold Pattern.parts at h
  simp only [sum4_add, sum4_mul] at h
  push_cast at h
  linarith

lemma sum4_rest_nonneg : 0 ≤ S.sum4 Pattern.rest := S.sum4_nonneg Pattern.rest_check

end FreeSets.System
