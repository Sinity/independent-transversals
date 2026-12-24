module

public import TwoInequalities.MatchingSum
public import TwoInequalities.Ring
public import TwoInequalities.Thin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# The matching sums for rows with links to at most two others

The inequality for a ring gives the sum of the inverses of the matching sums of all rows but one, for
all arrays in which every row has links to at most two others, of total mass at most `2`.
-/

@[expose] public section

namespace TwoInequalities

open Finset Function
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

variable {R : Type*} {e : R → R → ℝ} {A B C : Finset R}

/-! ### One ring -/

section Ring

variable {n : ℕ} {r : ZMod n → R} {a : ZMod n → ℝ}

/-- The rows `v, …, v + j - 1` of the ring. -/
noncomputable def segment (r : ZMod n → R) (v : ZMod n) (j : ℕ) : Finset R :=
  (range j).image fun i : ℕ ↦ r (v + i)

theorem segment_succ (v : ZMod n) (j : ℕ) :
    segment r v (j + 1) = insert (r (v + j)) (segment r v j) := by
  rw [segment, range_add_one, image_insert, segment]

theorem add_natCast_inj {v : ZMod n} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : v + (i : ZMod n) = v + j) : i = j := by
  have h' := (ZMod.natCast_eq_natCast_iff' i j n).mp (add_left_cancel h)
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

theorem notMem_segment (hr : Injective r) {v : ZMod n} {j : ℕ} (hj : j < n) :
    r (v + j) ∉ segment r v j := by
  intro h
  obtain ⟨i, hi, h⟩ := mem_image.mp h
  have hi := mem_range.mp hi
  exact hi.ne (add_natCast_inj (hi.trans hj) hj (hr h))

theorem segment_erase (hr : Injective r) {v : ZMod n} {j : ℕ} (hj : j < n) :
    (segment r v (j + 1)).erase (r (v + j)) = segment r v j := by
  rw [segment_succ, erase_insert (notMem_segment hr hj)]

theorem segment_front (v : ZMod n) (j : ℕ) :
    segment r v (j + 1) = insert (r v) (segment r (v + 1) j) := by
  ext x
  simp only [segment, mem_image, mem_range, mem_insert]
  constructor
  · rintro ⟨_ | i, hi, rfl⟩
    · simp
    · exact Or.inr ⟨i, by lia, by push_cast; ring_nf⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by lia, by simp⟩
    · exact ⟨i + 1, by lia, by push_cast; ring_nf⟩

theorem segment_erase_front (hr : Injective r) {v : ZMod n} {j : ℕ} (hj : j < n) :
    (segment r v (j + 1)).erase (r v) = segment r (v + 1) j := by
  rw [segment_front, erase_insert]
  intro h
  obtain ⟨i, hi, h⟩ := mem_image.mp h
  have hi := mem_range.mp hi
  have h1 : v + ((i + 1 : ℕ) : ZMod n) = v + (0 : ℕ) := by
    push_cast
    linear_combination hr h
  exact absurd (add_natCast_inj (by lia) (by lia) h1) (by lia)

theorem segment_self [NeZero n] (v : ZMod n) : segment r v n = univ.image r := by
  ext x
  simp only [segment, mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k - v).val, ZMod.val_lt _, by simp⟩

/-- The matching sum of a path in the ring. -/
theorem matchingSum_segment (symm : ∀ b c, e b c = e c b) (hr : Injective r)
    (far : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → e (r i) (r j) = 0)
    (ha : ∀ k, e (r k) (r (k + 1)) = a k * (2 - a (k + 1))) (v : ZMod n) (j : ℕ) (hj : j < n) :
    μ e (segment r v j) = chain a v j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [segment, matchingSum_empty, chain]
  | one => simp [segment, matchingSum_singleton, chain_one]
  | more j h1 h2 =>
    have hj1 : v + ((j + 1 : ℕ) : ZMod n) = v + j + 1 := by
      push_cast
      ring
    rw [segment_succ, matchingSum_insert symm (notMem_segment hr (by lia)), h2 (by lia),
      sum_eq_single (r (v + j)), segment_erase hr (by lia), h1 (by lia), chain_add_two, hj1,
      symm, ha]
    · intro c hc hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have hi := mem_range.mp hi
      have hij : i ≠ j := by
        rintro rfl
        exact hne rfl
      rw [far, zero_mul]
      · exact fun h ↦ hi.ne' (add_natCast_inj (by lia) (by lia) h)
      · intro h
        have h' : v + (i : ZMod n) = v + ((j + 2 : ℕ) : ZMod n) := by
          rw [h]
          push_cast
          ring
        exact absurd (add_natCast_inj (by lia) hj h') (by lia)
      · intro h
        rw [hj1] at h
        exact hij (add_natCast_inj (by lia) (by lia) (add_right_cancel h)).symm
    · intro h
      exact absurd (mem_image_of_mem _ (self_mem_range_succ j)) h

end Ring

/-- What we prove for a set of rows. -/
structure Good (e : R → R → ℝ) (A : Finset R) : Prop where
  two_le : 2 ≤ μ e A
  pos : ∀ b ∈ A, 0 < μ e (A.erase b)
  sum_le : ∑ b ∈ A, 1 / μ e (A.erase b) ≤ 1
  le_sum : 2 ≤ ∑ b ∈ A, μ e A / μ e (A.erase b)

/-- A ring with at least three rows. -/
theorem good_of_ring {n : ℕ} {r : ZMod (n + 3) → R} (h : Thin e (univ.image r)) (hr : Injective r)
    (far : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → e (r i) (r j) = 0) :
    Good e (univ.image r) := by
  have two_ne : (2 : ZMod (n + 3)) ≠ 0 := by
    intro h2
    have := add_natCast_inj (n := n + 3) (v := 0) (i := 2) (j := 0) (by lia) (by lia) (by simpa using h2)
    lia
  have one_ne : (1 : ZMod (n + 3)) ≠ 0 := by
    intro h2
    have := add_natCast_inj (n := n + 3) (v := 0) (i := 1) (j := 0) (by lia) (by lia) (by simpa using h2)
    lia
  have hmem : ∀ k, r k ∈ univ.image r := fun k ↦ mem_image_of_mem r (mem_univ k)
  have hmass : ∀ k, e (r (k - 1)) (r k) + e (r k) (r (k + 1)) ≤ 2 := by
    intro k
    have h1 : r (k - 1) ≠ r (k + 1) := fun h1 ↦ two_ne (by linear_combination -hr h1)
    refine le_trans ?_ (h.mass (r k) (hmem k))
    rw [h.symm (r (k - 1)), ← sum_pair (f := e (r k)) h1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ ↦ h.nonneg _ c
    have h2 : k - 1 ≠ k := fun h2 ↦ one_ne (by linear_combination -h2)
    have h3 : k + 1 ≠ k := fun h3 ↦ one_ne (by linear_combination h3)
    simp [insert_subset_iff, hr.ne h2, hr.ne h3]
  obtain ⟨a, ha, ha'⟩ := exists_fixed (fun k : ZMod (n + 3) ↦ k - 1) (fun k ↦ e (r k) (r (k + 1)))
    (fun k ↦ h.nonneg _ _) fun k ↦ by simpa [add_comm] using hmass k
  obtain ⟨b, hb, hb'⟩ := exists_fixed (fun k : ZMod (n + 3) ↦ k + 1) (fun k ↦ e (r (k - 1)) (r k))
    (fun k ↦ h.nonneg _ _) fun k ↦ by simpa using hmass k
  have h1 : ∀ k, e (r k) (r (k + 1)) = a k * (2 - a (k + 1)) := by
    intro k
    have h2 := ha' (k + 1)
    have h3 : a k ≠ 0 := by linarith [ha k]
    rw [add_sub_cancel_right] at h2
    rw [h2]
    field_simp
    ring
  have h1' : ∀ k, e (r k) (r (k + 1)) = (2 - b k) * (2 - (2 - b (k + 1))) := by
    intro k
    have h2 := hb' k
    have h3 : b (k + 1) ≠ 0 := by linarith [hb (k + 1)]
    rw [add_sub_cancel_right] at h2
    rw [h2]
    field_simp
    ring
  obtain ⟨h4, h5, h6⟩ := sum_one_div_chain_le (n := n + 2) (a := a) (a' := fun k ↦ 2 - b k)
    (fun k ↦ (ha k).1) (fun k ↦ (ha k).2) (fun k ↦ by linarith [hb k])
    fun k ↦ (h1 k).symm.trans (h1' k)
  have herase : ∀ v, μ e ((univ.image r).erase (r v)) = chain a (v + 1) (n + 2) := by
    intro v
    rw [← segment_self v, segment_erase_front hr (by lia),
      matchingSum_segment h.symm hr far h1 _ _ (by lia)]
  have hall : μ e (univ.image r) = ∏ k, a k + ∏ k, (2 - a k) := by
    have h0 : (-1 : ZMod (n + 3)) = 0 + ((n + 1 : ℕ) : ZMod (n + 3)) + 1 := by
      have := ZMod.natCast_self (n + 3)
      push_cast at this ⊢
      linear_combination -this
    have hlast : (0 : ZMod (n + 3)) + ((n + 2 : ℕ) : ZMod (n + 3)) = -1 := by
      rw [h0]
      push_cast
      ring
    have h7 : segment r 0 (n + 2) = (univ.image r).erase (r (-1)) := by
      rw [← segment_self 0, ← segment_erase hr (by lia : n + 2 < n + 3), hlast]
    have h8 : μ e (segment r 0 (n + 2)) = chain a 0 (n + 2) :=
      matchingSum_segment h.symm hr far h1 _ _ (by lia)
    -- The last row has links to the row before it and to the first row.
    have hne : r (0 + ((n + 1 : ℕ) : ZMod (n + 3))) ≠ r 0 := by
      intro h9
      have := add_natCast_inj (n := n + 3) (v := 0) (i := n + 1) (j := 0) (by lia) (by lia)
        (by simpa using hr h9)
      lia
    have hsub : {r (0 + ((n + 1 : ℕ) : ZMod (n + 3))), r 0} ⊆ segment r 0 (n + 2) := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (by simp), mem_image.mpr ⟨0, by simp, by simp⟩⟩
    have hlink := h1 (0 + ((n + 1 : ℕ) : ZMod (n + 3)))
    have hlink' := h1 (-1)
    rw [← h0] at hlink
    rw [neg_add_cancel] at hlink'
    rw [← insert_erase (hmem (-1)), ← h7, matchingSum_insert h.symm (by rw [h7]; simp), h8,
      ← sum_subset hsub, sum_pair hne, segment_erase hr (by lia), segment_erase_front hr (by lia),
      matchingSum_segment h.symm hr far h1 _ _ (by lia),
      matchingSum_segment h.symm hr far h1 _ _ (by lia), h.symm (r (-1)), hlink, hlink']
    · have e1 := chain_add_two (a := a) 0 (n + 1)
      have e2 := chain_front (a := a) 0 (n + 2)
      have e3 : chain a (0 + 1) (n + 2) = _ := chain.eq_2 a (0 + 1) (n + 1)
      have e4 := prod_range_add a 0
      have e5 := prod_range_add (fun k ↦ 2 - a k) 0
      rw [prod_range_succ'] at e5
      have e6 : ∀ i : ℕ, (0 : ZMod (n + 3)) + ((i + 1 : ℕ) : ZMod (n + 3)) = 0 + 1 + i := by
        intro i
        push_cast
        ring
      simp only [e6, Nat.cast_zero, add_zero] at e5
      rw [e4] at e2
      have e7 : (0 : ZMod (n + 3)) + 1 + ((n + 1 : ℕ) : ZMod (n + 3)) =
          0 + ((n + 1 : ℕ) : ZMod (n + 3)) + 1 := by ring
      rw [e7, ← h0] at e3
      rw [← h0] at e1
      linear_combination e2 - e1 + (2 - a 0) * e3 + e5
    · intro c hc hc'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have hi := mem_range.mp hi
      simp only [mem_insert, mem_singleton, not_or] at hc'
      rw [← hlast, far, zero_mul]
      · exact fun h9 ↦ hi.ne' (add_natCast_inj (by lia) (by lia) h9)
      · intro h9
        rw [hlast, neg_add_cancel] at h9
        exact hc'.2 (congrArg r h9)
      · intro h9
        refine hc'.1 (congrArg r ?_)
        rw [hlast, h0] at h9
        exact (add_right_cancel h9).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hall]
    exact two_le_prod_add_prod fun k ↦ (ha k).1
  · intro b hb
    obtain ⟨v, -, rfl⟩ := mem_image.mp hb
    rw [herase]
    exact h4 v
  · rw [sum_image hr.injOn]
    simpa only [herase] using h5
  · rw [sum_image hr.injOn, hall]
    simpa only [herase] using h6

/-! ### Unions -/

theorem Good.union_left (hB : Good e B) (hC : Good e C) (symm : ∀ b c, e b c = e c b)
    (hd : Disjoint B C) (h : ∀ b ∈ B, ∀ c ∈ C, e b c = 0) :
    (∀ b ∈ B, 0 < μ e ((B ∪ C).erase b)) ∧
      ∑ b ∈ B, 1 / μ e ((B ∪ C).erase b) ≤ 1 / 2 ∧
      2 ≤ ∑ b ∈ B, μ e (B ∪ C) / μ e ((B ∪ C).erase b) := by
  have hC2 : 0 < μ e C := by linarith [hC.two_le]
  have h1 : ∀ b ∈ B, μ e ((B ∪ C).erase b) =
      μ e (B.erase b) * μ e C := by
    intro b hb
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hb),
      matchingSum_union symm (hd.mono_left (erase_subset b B))
        fun c hc ↦ h c (mem_of_mem_erase hc)]
  refine ⟨fun b hb ↦ by rw [h1 b hb]; exact mul_pos (hB.pos b hb) hC2, ?_, ?_⟩
  · rw [sum_congr rfl fun b hb ↦ by rw [h1 b hb, ← div_div], ← sum_div]
    exact div_le_div₀ zero_le_one hB.sum_le two_pos hC.two_le
  · refine hB.le_sum.trans_eq (sum_congr rfl fun b hb ↦ ?_)
    rw [h1 b hb, matchingSum_union symm hd h, mul_div_mul_right _ _ hC2.ne']

theorem Good.union (hB : Good e B) (hC : Good e C) (symm : ∀ b c, e b c = e c b)
    (hd : Disjoint B C) (h : ∀ b ∈ B, ∀ c ∈ C, e b c = 0) : Good e (B ∪ C) := by
  obtain ⟨h1, h2, h5⟩ := hB.union_left hC symm hd h
  obtain ⟨h3, h4, h6⟩ := hC.union_left hB symm hd.symm fun c hc b hb ↦ (symm c b).trans (h b hb c hc)
  rw [union_comm C B] at h3 h4 h6
  refine ⟨?_, fun b hb ↦ (mem_union.mp hb).elim (h1 b) (h3 b), ?_, ?_⟩
  · rw [matchingSum_union symm hd h]
    nlinarith [hB.two_le, hC.two_le]
  · rw [sum_union hd]
    linarith
  · rw [sum_union hd]
    linarith

theorem good_singleton (b : R) : Good e {b} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matchingSum_singleton, matchingSum_empty]

theorem good_pair (h : Thin e A) {b c : R} (hb : b ∈ A) (hc : c ∈ A) (hne : b ≠ c) :
    Good e {b, c} := by
  have h2 : e b c ≤ 2 := (single_le_sum (fun c _ ↦ h.nonneg _ c)
    (mem_erase.mpr ⟨hne.symm, hc⟩)).trans (h.mass b hb)
  have h3 : ({b, c} : Finset R).erase b = {c} := by
    rw [erase_insert (by simpa using hne)]
  have h4 : ({b, c} : Finset R).erase c = {b} := by
    rw [pair_comm, erase_insert (by simpa using hne.symm)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matchingSum_pair h.symm hne]
    linarith
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [h3, matchingSum_singleton]
    · simp [mem_singleton.mp hx, h4, matchingSum_singleton]
  · rw [sum_pair hne, h3, h4, matchingSum_singleton, matchingSum_singleton]
    norm_num
  · rw [sum_pair hne, h3, h4, matchingSum_singleton, matchingSum_singleton,
      matchingSum_pair h.symm hne]
    linarith

/-- **Rows with links to at most two others.** -/
theorem Thin.good (h : Thin e A) (hA : A.Nonempty) : Good e A :=
  h.induction hA (fun b _ ↦ good_singleton b) (fun _ hb _ hc ↦ good_pair h hb hc)
    (fun _ _ hr hsub ↦ good_of_ring (h.mono hsub) hr)
    fun _ _ _ _ hd h0 hB hC ↦ hB.union hC h.symm hd h0

end TwoInequalities
