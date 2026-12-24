module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The signed sum over matchings

For weights `u` of the rows and an array `e` of link masses, `matchingSum u e A` is the sum over the
matchings `M` of pairs of rows in `A` of `(-1) ^ |M|` times the product of `e` over the pairs of `M` and
of `u` over the other rows of `A`. We define it by the expansion at one row and show that the expansion
holds at every row.
-/

@[expose] public section

namespace TwoInequalities

open Finset
open scoped Classical

variable {R : Type*} {u : R → ℝ} {e e' : R → R → ℝ} {A B C : Finset R} {b : R}

/-- The sum over the matchings of the rows in `A`, expanded at some row. -/
noncomputable def matchingSum (u : R → ℝ) (e : R → R → ℝ) (A : Finset R) : ℝ :=
  if h : A.Nonempty then
    u h.choose * matchingSum u e (A.erase h.choose) - ∑ c ∈ (A.erase h.choose).attach,
      e h.choose c * matchingSum u e ((A.erase h.choose).erase c)
  else 1
termination_by #A
decreasing_by
  · exact card_erase_lt_of_mem h.choose_spec
  · exact (card_erase_lt_of_mem c.2).trans (card_erase_lt_of_mem h.choose_spec)

/-- The expansion at the row `b`. -/
noncomputable def expansion (u : R → ℝ) (e : R → R → ℝ) (A : Finset R) (b : R) : ℝ :=
  u b * matchingSum u e (A.erase b) - ∑ c ∈ A.erase b, e b c * matchingSum u e ((A.erase b).erase c)

theorem matchingSum_empty : matchingSum u e ∅ = 1 := by
  rw [matchingSum]
  simp

theorem exists_eq_expansion (hA : A.Nonempty) : ∃ a ∈ A, matchingSum u e A = expansion u e A a := by
  refine ⟨hA.choose, hA.choose_spec, ?_⟩
  rw [matchingSum, dite_eq_left hA, expansion]
  congr 1
  exact sum_attach _ fun c ↦ e hA.choose c * matchingSum u e ((A.erase hA.choose).erase c)

/-- Expand at `a` and then at `b`. -/
theorem expansion_eq {a : R} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (ih : ∀ S, #S < #A → b ∈ S → matchingSum u e S = expansion u e S b) :
    expansion u e A a = u a * u b * matchingSum u e ((A.erase a).erase b) -
      e a b * matchingSum u e ((A.erase a).erase b) -
      ∑ c ∈ (A.erase a).erase b, (u b * e a c + u a * e b c) *
        matchingSum u e (((A.erase a).erase b).erase c) +
      ∑ c ∈ (A.erase a).erase b, ∑ d ∈ ((A.erase a).erase b).erase c,
        e a c * e b d * matchingSum u e ((((A.erase a).erase b).erase c).erase d) := by
  have hb' : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hlt := card_erase_lt_of_mem ha
  rw [expansion, ih _ hlt hb', expansion, ← add_sum_erase _ _ hb']
  have h1 : ∀ c ∈ (A.erase a).erase b, e a c * matchingSum u e ((A.erase a).erase c) =
      u b * (e a c * matchingSum u e (((A.erase a).erase b).erase c)) -
        ∑ d ∈ ((A.erase a).erase b).erase c,
          e a c * e b d * matchingSum u e ((((A.erase a).erase b).erase c).erase d) := by
    intro c hc
    obtain ⟨hcb, hc⟩ := mem_erase.mp hc
    rw [ih _ ((card_erase_lt_of_mem hc).trans hlt) (mem_erase.mpr ⟨hcb.symm, hb'⟩), expansion,
      erase_right_comm (a := c), mul_sub, mul_sum]
    simp only [mul_assoc]
    ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- The expansion holds at every row. -/
theorem matchingSum_eq (symm : ∀ b c, e b c = e c b) (hb : b ∈ A) :
    matchingSum u e A = expansion u e A b := by
  induction hn : #A using Nat.strong_induction_on generalizing A b with
  | _ n ih =>
    subst hn
    obtain ⟨a, ha, h⟩ := exists_eq_expansion (u := u) (e := e) ⟨b, hb⟩
    rw [h]
    by_cases hab : a = b
    · rw [hab]
    rw [expansion_eq ha hb hab fun S hS hbS ↦ ih _ hS hbS rfl,
      expansion_eq hb ha (Ne.symm hab) fun S hS haS ↦ ih _ hS haS rfl, erase_right_comm (a := b),
      symm b a, mul_comm (u b)]
    congr 1
    · simp only [add_comm (u a * _)]
    · rw [sum_comm' (t' := (A.erase a).erase b) (s' := fun d ↦ ((A.erase a).erase b).erase d)
        fun c d ↦ by simp only [mem_erase]; tauto]
      refine sum_congr rfl fun d _ ↦ sum_congr rfl fun c _ ↦ ?_
      rw [erase_right_comm (a := c), mul_comm (e a c)]

theorem matchingSum_insert (symm : ∀ b c, e b c = e c b) (hb : b ∉ A) :
    matchingSum u e (insert b A) =
      u b * matchingSum u e A - ∑ c ∈ A, e b c * matchingSum u e (A.erase c) := by
  rw [matchingSum_eq symm (mem_insert_self b A), expansion, erase_insert hb]

theorem matchingSum_singleton : matchingSum u e {b} = u b := by
  obtain ⟨a, ha, h⟩ := exists_eq_expansion (u := u) (e := e) (singleton_nonempty b)
  rw [h, mem_singleton.mp ha, expansion]
  simp [matchingSum_empty]

theorem matchingSum_pair {c : R} (symm : ∀ b c, e b c = e c b) (h : b ≠ c) :
    matchingSum u e {b, c} = u b * u c - e b c := by
  rw [matchingSum_insert symm (by simpa using h)]
  simp only [matchingSum_singleton, sum_singleton, erase_singleton, matchingSum_empty,
    mul_one]

/-- Only the links between two rows of `A` count. -/
theorem matchingSum_congr (symm : ∀ b c, e b c = e c b) (symm' : ∀ b c, e' b c = e' c b)
    (h : ∀ b ∈ A, ∀ c ∈ A, e b c = e' b c) : matchingSum u e A = matchingSum u e' A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨b, hb⟩ := A.eq_empty_or_nonempty
    · simp only [matchingSum_empty]
    have hlt := card_erase_lt_of_mem hb
    have hA : ∀ S ⊆ A, #S < #A → matchingSum u e S = matchingSum u e' S := fun S hS hlt ↦
      ih _ hlt (fun b hb c hc ↦ h b (hS hb) c (hS hc)) rfl
    rw [matchingSum_eq symm hb, matchingSum_eq symm' hb, expansion, expansion,
      hA _ (erase_subset _ _) hlt]
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    rw [h b hb c (mem_of_mem_erase hc), hA _ ((erase_subset _ _).trans (erase_subset _ _))
      ((card_erase_lt_of_mem hc).trans hlt)]

/-- Two sets of rows without links between them. -/
theorem matchingSum_union (symm : ∀ b c, e b c = e c b) (hd : Disjoint B C)
    (h : ∀ b ∈ B, ∀ c ∈ C, e b c = 0) :
    matchingSum u e (B ∪ C) = matchingSum u e B * matchingSum u e C := by
  induction hn : #B using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨b, hb⟩ := B.eq_empty_or_nonempty
    · rw [empty_union, matchingSum_empty, one_mul]
    have hlt := card_erase_lt_of_mem hb
    have hB : ∀ S ⊆ B, #S < #B → matchingSum u e (S ∪ C) = matchingSum u e S * matchingSum u e C :=
      fun S hS hlt ↦ ih _ hlt (hd.mono_left hS) (fun b hb ↦ h b (hS hb)) rfl
    have h1 : (B ∪ C).erase b = B.erase b ∪ C := by
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hb)]
    rw [matchingSum_eq symm (mem_union_left C hb), matchingSum_eq symm hb, expansion, expansion, h1,
      hB _ (erase_subset _ _) hlt, sum_union (hd.mono_left (erase_subset _ _)),
      sum_eq_zero (s := C) fun c hc ↦ by rw [h b hb c hc, zero_mul], add_zero, sub_mul, sum_mul,
      mul_assoc]
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd (mem_of_mem_erase hc)),
      hB _ ((erase_subset _ _).trans (erase_subset _ _)) ((card_erase_lt_of_mem hc).trans hlt),
      mul_assoc]

end TwoInequalities
