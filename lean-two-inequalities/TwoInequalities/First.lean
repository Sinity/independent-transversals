module

public import TwoInequalities.Systems
public import TwoInequalities.OnePartner
public import TwoInequalities.Second
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The first inequality for labels with one partner row

If moreover every row is linked to at most two others, the counts are the matching sums of a thin
array, and there the first inequality comes with the second. Two labels of mass `1` in every row are a
special case.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R} {x e : R → R → ℝ}

/-- The sum of the quotients of the count of all rows and of all rows but one is at least `2`. -/
def First (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  2 ≤ ∑ r, count G m 0 univ / count G m 0 (univ.erase r)

/-- **All partners of a label in one row, and every row linked to at most two others.** -/
theorem first_of_onePartnerRow [Nonempty R] (one : OnePartnerRow G) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (two : ∀ b, #{c | link G m b c ≠ 0} ≤ 2) : First G m := by
  have h := ((thin_link hm rows load two).good univ_nonempty).le_sum
  simpa only [First, count_eq_matchingSum (one.onePartnerIn _) rows, matchingSum_zero] using h

/-- Two labels of mass `1` in conflict with the same label are equal. -/
theorem eq_of_adj_of_adj (one : ∀ v, m v = 1) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    {v u w : Σ r, L r} (hu : u.1 ≠ v.1) (hw : w.1 ≠ v.1) (hvu : G.Adj v u) (hvw : G.Adj v w) :
    u = w := by
  by_contra hne
  have h1 : ∑ t ∈ {u, w}, conflict G v t * m t ≤ ∑ t, conflict G v t * m t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ ↦ by
      rw [one, mul_one]
      exact conflict_nonneg v t
  rw [sum_pair hne, conflict, conflict, ite_eq_left ⟨hu, hvu⟩, ite_eq_left ⟨hw, hvw⟩, one, one] at h1
  linarith [load v]

/-- **Two labels of mass `1` in every row.** -/
theorem first_of_two_labels [Nonempty R] (one : ∀ v, m v = 1) (card : ∀ r, Fintype.card (L r) = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : First G m := by
  refine first_of_onePartnerRow (fun v u w hu hw hu' hw' ↦
    congrArg Sigma.fst (eq_of_adj_of_adj one load hu' hw' hu hw)) (fun v ↦ by simp [one])
    (fun r ↦ by simp [one, card]) load fun b ↦ ?_
  -- Send a linked row to a label of `b` with a partner in it.
  have h : ∀ c ∈ ({c | link G m b c ≠ 0} : Finset R), ∃ a : L b, c ≠ b ∧
      ∃ a', G.Adj ⟨b, a⟩ ⟨c, a'⟩ := by
    intro c hc
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hc).2
    obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨h1, h2⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul ha'))
    exact ⟨a, h1, a', h2⟩
  have : Nonempty (L b) := Fintype.card_pos_iff.mp (by rw [card]; exact two_pos)
  choose! f hf using h
  rw [← card b, ← card_univ]
  refine card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) fun c hc d hd hcd ↦ ?_
  obtain ⟨h1, a', h2⟩ := hf c hc
  obtain ⟨h3, a'', h4⟩ := hf d hd
  rw [← hcd] at h4
  exact congrArg Sigma.fst (eq_of_adj_of_adj (u := ⟨c, a'⟩) (w := ⟨d, a''⟩) one load h1 h3 h2 h4)

end TwoInequalities
