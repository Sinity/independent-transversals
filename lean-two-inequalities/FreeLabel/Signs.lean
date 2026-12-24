module

public import TwoInequalities.MatchingSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Signs in the path identity for matching sums

The path identity of Heilmann and Lieb writes `Q(S - a) * Q(S - b) - Q(S) * Q(S - a - b)` as a sum
over the paths from `a` to `b`. If every point has a sign and the weight of a pair has the product
of the two signs, all terms have the sign of `a` times that of `b`. We prove this by the induction
that gives the identity.
-/

public section

namespace TwoInequalities

open Finset
open scoped Classical

variable {V : Type*} {x : V → ℝ} {e : V → V → ℝ}

/-- One step of the path identity. -/
theorem path_step (symm : ∀ a b, e a b = e b a) {S : Finset V} {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) :
    matchingSum x e (S.erase a) * matchingSum x e (S.erase b) -
        matchingSum x e S * matchingSum x e ((S.erase a).erase b) =
      e a b * matchingSum x e ((S.erase a).erase b) ^ 2 + ∑ y ∈ (S.erase a).erase b, e a y *
        (matchingSum x e ((S.erase a).erase y) * matchingSum x e ((S.erase a).erase b) -
          matchingSum x e (S.erase a) * matchingSum x e (((S.erase a).erase y).erase b)) := by
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have ha' : a ∈ S.erase b := mem_erase.mpr ⟨hab, ha⟩
  rw [matchingSum_eq symm ha, matchingSum_eq symm ha', expansion, expansion,
    erase_right_comm (a := b), ← add_sum_erase _ _ hb']
  have h : ∀ y, ((S.erase a).erase y).erase b = ((S.erase a).erase b).erase y := fun y ↦
    erase_right_comm
  simp only [h, mul_sub, sum_sub_distrib]
  have h1 : ∑ y ∈ (S.erase a).erase b, e a y * (matchingSum x e ((S.erase a).erase y) *
      matchingSum x e ((S.erase a).erase b)) = (∑ y ∈ (S.erase a).erase b,
        e a y * matchingSum x e ((S.erase a).erase y)) * matchingSum x e ((S.erase a).erase b) := by
    rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ y ∈ (S.erase a).erase b, e a y * (matchingSum x e (S.erase a) *
      matchingSum x e (((S.erase a).erase b).erase y)) = matchingSum x e (S.erase a) *
        ∑ y ∈ (S.erase a).erase b, e a y * matchingSum x e (((S.erase a).erase b).erase y) := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  rw [h1, h2]
  ring

/-- All paths from `a` to `b` have the same sign. -/
theorem path_sign (symm : ∀ a b, e a b = e b a) {τ : V → ℝ} (hτ : ∀ a, τ a ^ 2 = 1)
    (he : ∀ a b, 0 ≤ τ a * τ b * e a b) {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : 0 ≤ τ a * τ b * (matchingSum x e (S.erase a) * matchingSum x e (S.erase b) -
      matchingSum x e S * matchingSum x e ((S.erase a).erase b)) := by
  induction hn : #S using Nat.strong_induction_on generalizing S a with
  | _ n ih =>
    subst hn
    rw [path_step symm ha hb hab, mul_add, mul_sum]
    refine add_nonneg ?_ (sum_nonneg fun y hy ↦ ?_)
    · rw [← mul_assoc]
      exact mul_nonneg (he a b) (sq_nonneg _)
    · obtain ⟨hyb, hy⟩ := mem_erase.mp hy
      have h := mul_nonneg (he a y)
        (ih _ (card_erase_lt_of_mem ha) hy (mem_erase.mpr ⟨hab.symm, hb⟩) hyb rfl)
      refine h.trans_eq ?_
      linear_combination (τ a * τ b * e a y *
        (matchingSum x e ((S.erase a).erase y) * matchingSum x e ((S.erase a).erase b) -
          matchingSum x e (S.erase a) * matchingSum x e (((S.erase a).erase y).erase b))) * hτ y

end TwoInequalities
