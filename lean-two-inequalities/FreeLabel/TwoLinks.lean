module

public import FreeLabel.Forest
public import TwoInequalities.Second
import TwoInequalities.Cycle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Rows linked to at most two others, with free labels

We compare the count with the matching sums of the link masses. For matching sums the inequality
(6.4) is proved for one row, two rows and a ring. In a ring it follows from an identity between the
matching sums of the paths that remain when one, two or three neighbouring rows are left out.
-/

@[expose] public section

namespace FreeLabel

open Finset Function TwoInequalities
open scoped Classical

variable {R : Type*} {e : R → R → ℝ} {u : R → ℝ} {A : Finset R}

/-- The inequality (6.4) for matching sums, where the free label of row `b` has mass `u b - 2`. -/
structure PathBound (u : R → ℝ) (e : R → R → ℝ) (A : Finset R) : Prop where
  pos : 0 < matchingSum u e A
  sum_nonneg : 0 ≤ ∑ b ∈ A, (matchingSum u e A / matchingSum u e (A.erase b) -
    (u b ^ 2 - 4) * (matchingSum u e (A.erase b) / matchingSum u e A))

/-- The terms of the sum for one row. The numbers `A`, `L'`, `R'`, `B` are the matching sums without
this row and without its neighbours, and `S` is that of the whole ring. -/
theorem term_ge {u S A A₁ A₂ L' R' B k k' : ℝ} (hA : 0 < A) (hk : 0 ≤ k)
    (hk' : 0 ≤ k') (hS : S = u * A - (k * R' + k' * L')) (h1 : A₁ = u * L' - k * B)
    (h2 : A₂ = u * R' - k' * B) (h3 : A * B ≤ L' * R') :
    4 * A - 2 * (k' * A₁) - 2 * (k * A₂) ≤ S ^ 2 / A - (u ^ 2 - 4) * A := by
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hk hk')
  rw [← sub_nonneg]
  have e1 : S ^ 2 / A - (u ^ 2 - 4) * A - (4 * A - 2 * (k' * A₁) - 2 * (k * A₂)) =
      ((k * R' - k' * L') ^ 2 + 4 * (k * k' * (L' * R') - k * k' * (A * B))) / A := by
    rw [hS, h1, h2]
    field_simp
    ring
  rw [e1]
  exact div_nonneg (add_nonneg (sq_nonneg _) (by linarith)) hA.le

section Ring

variable {n : ℕ} {r : ZMod (n + 3) → R}

theorem natCast_eq_neg (n : ℕ) : (n : ZMod (n + 3)) = -3 := by
  have h := ZMod.natCast_self (n + 3)
  push_cast at h
  linear_combination h

theorem mem_segment (hr : Injective r) (v : ZMod (n + 3)) {i j : ℕ} (hi : i < n + 3)
    (hj : j ≤ n + 3) : r (v + i) ∈ segment r v j ↔ i < j := by
  constructor
  · intro h
    obtain ⟨k, hk, h⟩ := mem_image.mp h
    have hk := mem_range.mp hk
    exact add_natCast_inj (hk.trans_le hj) hi (hr h) ▸ hk
  · exact fun h ↦ mem_image_of_mem (fun i : ℕ ↦ r (v + i)) (mem_range.mpr h)

theorem segment_subset (v : ZMod (n + 3)) (j : ℕ) : segment r v j ⊆ univ.image r := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem r (mem_univ _)

variable (symm : ∀ b c, e b c = e c b) (hr : Injective r)
  (far : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → e (r i) (r j) = 0)
include symm hr far

/-- A row of the ring has links only to the next and to the previous row. -/
theorem sum_neighbours {B : Finset R} (hB : B ⊆ univ.image r) {v : ZMod (n + 3)} (hv : r v ∉ B)
    (f : R → ℝ) : ∑ c ∈ B, e (r v) c * f c =
      (if r (v + 1) ∈ B then e (r v) (r (v + 1)) * f (r (v + 1)) else 0) +
        if r (v - 1) ∈ B then e (r (v - 1)) (r v) * f (r (v - 1)) else 0 := by
  have h2 : (2 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (n + 3)) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 (n + 3)).mp h')
    lia
  have h1 : ∀ c ∈ B, e (r v) c * f c =
      (if c = r (v + 1) then e (r v) c * f c else 0) +
        if c = r (v - 1) then e (r v) c * f c else 0 := by
    intro c hc
    obtain ⟨w, -, rfl⟩ := mem_image.mp (hB hc)
    have hne : v ≠ w := by
      rintro rfl
      exact hv hc
    by_cases h3 : w = v + 1
    · rw [ite_eq_left (congrArg r h3), ite_eq_right fun h ↦ h2 ?_, add_zero]
      linear_combination hr h - h3
    by_cases h4 : w = v - 1
    · rw [ite_eq_right fun h ↦ h3 (hr h), ite_eq_left (congrArg r h4), zero_add]
    · rw [ite_eq_right fun h ↦ h3 (hr h), ite_eq_right fun h ↦ h4 (hr h),
        far v w hne h3 fun h ↦ h4 (by linear_combination -h)]
      simp
  rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', sum_ite_eq', symm (r (v - 1))]

/-- One row more at the end of a path. -/
theorem segment_back (v : ZMod (n + 3)) {j : ℕ} (hj : j + 2 < n + 3) :
    matchingSum u e (segment r v (j + 2)) =
      u (r (v + j + 1)) * matchingSum u e (segment r v (j + 1)) -
        e (r (v + j)) (r (v + j + 1)) * matchingSum u e (segment r v j) := by
  have e1 : v + ((j + 1 : ℕ) : ZMod (n + 3)) = v + j + 1 := by
    push_cast
    ring
  have e2 : v + (j : ZMod (n + 3)) + 1 + 1 = v + ((j + 2 : ℕ) : ZMod (n + 3)) := by
    push_cast
    ring
  have h1 := notMem_segment hr (v := v) (j := j + 1) (by lia)
  rw [segment_succ, matchingSum_insert symm h1]
  rw [e1] at h1 ⊢
  rw [sum_neighbours symm hr far (segment_subset v _) h1, add_sub_cancel_right, e2,
    ite_eq_right fun h ↦ absurd ((mem_segment hr v hj (by lia)).mp h) (by lia),
    ite_eq_left ((mem_segment hr v (by lia) (by lia)).mpr (Nat.lt_succ_self j)), zero_add,
    segment_erase hr (by lia)]

/-- One row more at the beginning of a path. -/
theorem segment_front_sum (v : ZMod (n + 3)) {j : ℕ} (hj : j + 2 < n + 3) :
    matchingSum u e (segment r v (j + 2)) =
      u (r v) * matchingSum u e (segment r (v + 1) (j + 1)) -
        e (r v) (r (v + 1)) * matchingSum u e (segment r (v + 1 + 1) j) := by
  have e1 : v = v + 1 + ((n + 2 : ℕ) : ZMod (n + 3)) := by
    push_cast
    linear_combination -natCast_eq_neg n
  have e2 : v - 1 = v + 1 + ((n + 1 : ℕ) : ZMod (n + 3)) := by
    push_cast
    linear_combination -natCast_eq_neg n
  have e3 : r (v + 1) ∈ segment r (v + 1) (j + 1) := by
    simpa using (mem_segment hr (v + 1) (i := 0) (j := j + 1) (by lia) (by lia)).mpr (by lia)
  have h1 : r v ∉ segment r (v + 1) (j + 1) := by
    have h := (mem_segment hr (v + 1) (i := n + 2) (j := j + 1) (by lia) (by lia)).not.mpr (by lia)
    rwa [← e1] at h
  rw [segment_front, matchingSum_insert symm h1,
    sum_neighbours symm hr far (segment_subset _ _) h1, ite_eq_left e3, e2,
    ite_eq_right fun h ↦ absurd ((mem_segment hr (v + 1) (by lia) (by lia)).mp h) (by lia),
    add_zero, segment_erase_front hr (by lia)]

/-- The whole ring, expanded at one row. -/
theorem ring_eq_sub (v : ZMod (n + 3)) : matchingSum u e (univ.image r) =
    u (r v) * matchingSum u e (segment r (v + 1) (n + 2)) -
      (e (r v) (r (v + 1)) * matchingSum u e (segment r (v + 1 + 1) (n + 1)) +
        e (r (v - 1)) (r v) * matchingSum u e (segment r (v + 1) (n + 1))) := by
  have e2 : v - 1 = v + 1 + ((n + 1 : ℕ) : ZMod (n + 3)) := by
    push_cast
    linear_combination -natCast_eq_neg n
  have e3 : r (v + 1) ∈ segment r (v + 1) (n + 2) := by
    simpa using (mem_segment hr (v + 1) (i := 0) (j := n + 2) (by lia) (by lia)).mpr (by lia)
  have e4 : r (v - 1) ∈ segment r (v + 1) (n + 2) := by
    rw [e2]
    exact (mem_segment hr (v + 1) (by lia) (by lia)).mpr (by lia)
  have h0 := segment_erase_front hr (v := v) (j := n + 2) (by lia)
  have h1 : r v ∉ segment r (v + 1) (n + 2) := h0 ▸ notMem_erase _ _
  rw [← segment_self v, segment_front, matchingSum_insert symm h1,
    sum_neighbours symm hr far (segment_subset _ _) h1, ite_eq_left e3, ite_eq_left e4,
    segment_erase_front hr (by lia)]
  congr 4
  rw [e2, segment_erase hr (by lia)]

variable (nonneg : ∀ b c, 0 ≤ e b c)
  (mass : ∀ v, e (r (v - 1)) (r v) + e (r v) (r (v + 1)) ≤ 2) (hu : ∀ b, 2 < u b)
include nonneg mass hu

/-- Paths grow at the beginning. -/
theorem front_growth (j : ℕ) (hj : j + 1 < n + 3) (v : ZMod (n + 3)) :
    0 < matchingSum u e (segment r (v + 1) j) ∧
      matchingSum u e (segment r (v + 1) j) ≤ matchingSum u e (segment r v (j + 1)) ∧
        e (r (v - 1)) (r v) * matchingSum u e (segment r (v + 1) j) ≤
          matchingSum u e (segment r v (j + 1)) := by
  induction j generalizing v with
  | zero =>
    have h1 := hu (r v)
    have h2 := mass v
    have h3 := nonneg (r v) (r (v + 1))
    simp only [TwoInequalities.segment, range_zero, image_empty, matchingSum_empty, zero_add,
      range_one, image_singleton, Nat.cast_zero, add_zero, matchingSum_singleton, mul_one]
    exact ⟨one_pos, by linarith, by linarith⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by lia) (v + 1)
    rw [add_sub_cancel_right] at h3
    have h4 := mass v
    have h5 := nonneg (r v) (r (v + 1))
    have h6 := h1.trans_le h2
    have h7 := mul_lt_mul_of_pos_right (hu (r v)) h6
    have h8 := mul_le_mul_of_nonneg_left h2 h5
    have h9 := mul_le_mul_of_nonneg_right h4 h6.le
    rw [segment_front_sum symm hr far v hj]
    exact ⟨h6, by linarith, by linarith⟩

theorem segment_pos (j : ℕ) (hj : j + 1 < n + 3) (v : ZMod (n + 3)) :
    0 < matchingSum u e (segment r v j) := by
  simpa using (front_growth symm hr far nonneg mass hu j hj (v - 1)).1

/-- Paths grow at the end. -/
theorem back_growth (j : ℕ) (hj : j + 1 < n + 3) (v : ZMod (n + 3)) :
    matchingSum u e (segment r v j) ≤ matchingSum u e (segment r v (j + 1)) ∧
      e (r (v + j)) (r (v + j + 1)) * matchingSum u e (segment r v j) ≤
        matchingSum u e (segment r v (j + 1)) := by
  induction j with
  | zero =>
    have h1 := hu (r v)
    have h2 := mass v
    have h3 := nonneg (r v) (r (v + 1))
    have h4 := nonneg (r (v - 1)) (r v)
    simp only [TwoInequalities.segment, range_zero, image_empty, matchingSum_empty, zero_add,
      range_one, image_singleton, Nat.cast_zero, add_zero, matchingSum_singleton, mul_one]
    exact ⟨by linarith, by linarith⟩
  | succ j ih =>
    obtain ⟨h2, h3⟩ := ih (by lia)
    have h1 := segment_pos symm hr far nonneg mass hu (u := u) j (by lia) v
    have e1 : v + ((j + 1 : ℕ) : ZMod (n + 3)) = v + j + 1 := by
      push_cast
      ring
    have h4 := mass (v + j + 1)
    rw [add_sub_cancel_right] at h4
    have h5 := nonneg (r (v + j)) (r (v + j + 1))
    have h5' := nonneg (r (v + j + 1)) (r (v + j + 1 + 1))
    have h6 := h1.trans_le h2
    have h7 := mul_lt_mul_of_pos_right (hu (r (v + j + 1))) h6
    have h8 := mul_le_mul_of_nonneg_left h2 h5
    have h9 := mul_le_mul_of_nonneg_right h4 h6.le
    have h10 := mul_nonneg h5' h6.le
    rw [e1, segment_back symm hr far v hj]
    exact ⟨by linarith, by linarith⟩

omit mass hu in
/-- Two overlapping paths, against their union and their intersection. -/
theorem mul_segment_le (j : ℕ) (hj : j + 2 < n + 3) (v : ZMod (n + 3)) :
    matchingSum u e (segment r v (j + 2)) * matchingSum u e (segment r (v + 1) j) ≤
      matchingSum u e (segment r v (j + 1)) * matchingSum u e (segment r (v + 1) (j + 1)) := by
  induction j with
  | zero =>
    have h1 := nonneg (r v) (r (v + 1))
    rw [segment_back symm hr far v hj]
    simp only [TwoInequalities.segment, range_zero, image_empty, matchingSum_empty, zero_add,
      range_one, image_singleton, Nat.cast_zero, add_zero, matchingSum_singleton, mul_one]
    linarith
  | succ j ih =>
    have e1 : v + ((j + 1 : ℕ) : ZMod (n + 3)) = v + 1 + j := by
      push_cast
      ring
    have h1 := mul_le_mul_of_nonneg_left (ih (by lia)) (nonneg (r (v + 1 + j)) (r (v + 1 + j + 1)))
    rw [segment_back symm hr far v hj, segment_back symm hr far (v + 1) (by lia), e1]
    linarith

/-- **A ring of rows.** -/
theorem pathBound_ring : PathBound u e (univ.image r) := by
  set S := matchingSum u e (univ.image r) with hS
  let A : ZMod (n + 3) → ℝ := fun v ↦ matchingSum u e (segment r (v + 1) (n + 2))
  let k : ZMod (n + 3) → ℝ := fun v ↦ e (r v) (r (v + 1))
  have hk : ∀ v, k (v - 1) = e (r (v - 1)) (r v) := fun v ↦ by simp only [k, sub_add_cancel]
  have hA : ∀ v, 0 < A v := fun v ↦ by
    obtain ⟨h1, h2, -⟩ := front_growth symm hr far nonneg mass hu (n + 1) (by lia) (v + 1)
    exact h1.trans_le h2
  have cast1 : ∀ v : ZMod (n + 3), v + 1 + ((n + 1 : ℕ) : ZMod (n + 3)) = v - 1 := fun v ↦ by
    push_cast
    linear_combination natCast_eq_neg n
  have cast2 : ∀ v : ZMod (n + 3), v + 1 + 1 + (n : ZMod (n + 3)) = v - 1 := fun v ↦ by
    linear_combination natCast_eq_neg n
  have hpos : 0 < S := by
    have h1 := ring_eq_sub symm hr far (u := u) 0
    have h2 := (front_growth symm hr far nonneg mass hu (n + 1) (by lia) (0 + 1)).2.2
    have h3 := (back_growth symm hr far nonneg mass hu (n + 1) (by lia) (0 + 1)).2
    rw [add_sub_cancel_right] at h2
    rw [cast1, sub_add_cancel] at h3
    have h4 := mul_lt_mul_of_pos_right (hu (r 0)) (hA 0)
    simp only [A] at h4
    linarith
  have herase : ∀ v, (univ.image r).erase (r v) = segment r (v + 1) (n + 2) := fun v ↦ by
    rw [← segment_self v, segment_erase_front hr (by lia)]
  refine ⟨hpos, ?_⟩
  rw [sum_image hr.injOn]
  simp only [herase, ← hS]
  have key : ∀ v, 4 * A v - 2 * (k (v - 1) * A (v - 1)) - 2 * (k v * A (v + 1)) ≤
      S ^ 2 / A v - (u (r v) ^ 2 - 4) * A v := by
    intro v
    refine term_ge (L' := matchingSum u e (segment r (v + 1) (n + 1)))
      (R' := matchingSum u e (segment r (v + 1 + 1) (n + 1)))
      (B := matchingSum u e (segment r (v + 1 + 1) n)) (hA v) (nonneg _ _) (nonneg _ _) ?_ ?_ ?_
      (mul_segment_le symm hr far nonneg n (by lia) (v + 1))
    · rw [hk]
      exact ring_eq_sub symm hr far v
    · simp only [A, sub_add_cancel]
      exact segment_front_sum symm hr far v (by lia)
    · have h1 := segment_back symm hr far (u := u) (v + 1 + 1) (j := n) (by lia)
      rw [cast2, sub_add_cancel] at h1
      rw [hk]
      exact h1
  have hsum : 0 ≤ ∑ v, (S ^ 2 / A v - (u (r v) ^ 2 - 4) * A v) := by
    refine le_trans ?_ (sum_le_sum fun v _ ↦ key v)
    have s1 : ∑ v, k (v - 1) * A (v - 1) = ∑ v, k v * A v :=
      (Equiv.subRight (1 : ZMod (n + 3))).sum_comp fun v ↦ k v * A v
    have s2 : ∑ v, k v * A (v + 1) = ∑ v, k (v - 1) * A v := by
      rw [← (Equiv.subRight (1 : ZMod (n + 3))).sum_comp fun v ↦ k v * A (v + 1)]
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, s1, s2, mul_sum, mul_sum,
      mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_nonneg fun v _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (mass v) (hA v).le
    rw [← hk] at h1
    simp only [k] at h1 ⊢
    linarith
  refine (div_nonneg hsum hpos.le).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  have h1 := (hA v).ne'
  have h2 := hpos.ne'
  simp only [A] at h1 ⊢
  field_simp

end Ring

theorem pathBound_singleton (b : R) (hb : 2 < u b) : PathBound u e {b} := by
  have h0 : 0 < u b := by linarith
  refine ⟨by rwa [matchingSum_singleton], ?_⟩
  rw [sum_singleton, erase_singleton, matchingSum_empty, matchingSum_singleton]
  have : u b / 1 - (u b ^ 2 - 4) * (1 / u b) = 4 / u b := by
    field_simp
    ring
  rw [this]
  positivity

theorem pathBound_pair (symm : ∀ b c, e b c = e c b) (nonneg : ∀ b c, 0 ≤ e b c) {b c : R}
    (hbc : b ≠ c) (hb : 2 < u b) (hc : 2 < u c) (h : e b c ≤ 2) : PathBound u e {b, c} := by
  have h0 := nonneg b c
  have h1 : 0 < u b * u c - e b c := by nlinarith
  have hb0 : 0 < u b := by linarith
  have hc0 : 0 < u c := by linarith
  refine ⟨by rwa [matchingSum_pair symm hbc], ?_⟩
  have e1 : ({b, c} : Finset R).erase b = {c} := by simp [hbc]
  have e2 : ({b, c} : Finset R).erase c = {b} := by
    rw [pair_comm]
    simp [hbc.symm]
  rw [sum_pair hbc, e1, e2, matchingSum_pair symm hbc, matchingSum_singleton,
    matchingSum_singleton]
  generalize e b c = k at *
  generalize u b = x at *
  generalize u c = y at *
  have e3 : (x * y - k) / y - (x ^ 2 - 4) * (y / (x * y - k)) +
      ((x * y - k) / x - (y ^ 2 - 4) * (x / (x * y - k))) =
        (x + y) * (4 * (x * y) - 2 * k * (x * y) + k ^ 2) / (x * y * (x * y - k)) := by
    have := h1.ne'
    field_simp
    ring
  rw [e3]
  have h2 : 0 ≤ (4 - 2 * k) * (x * y) := mul_nonneg (by linarith) (by positivity)
  exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)

theorem PathBound.union (symm : ∀ b c, e b c = e c b) {B C : Finset R} (hd : Disjoint B C)
    (h : ∀ b ∈ B, ∀ c ∈ C, e b c = 0) (hB : PathBound u e B) (hC : PathBound u e C) :
    PathBound u e (B ∪ C) := by
  have hB0 := hB.pos.ne'
  have hC0 := hC.pos.ne'
  have h1 := matchingSum_union (u := u) symm hd h
  refine ⟨h1 ▸ mul_pos hB.pos hC.pos, ?_⟩
  rw [sum_union hd]
  refine (add_nonneg hB.sum_nonneg hC.sum_nonneg).trans_eq ?_
  congr 1 <;> refine sum_congr rfl fun b hb ↦ ?_
  · rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hb),
      matchingSum_union symm (hd.mono_left (erase_subset b B))
      fun c hc ↦ h c (mem_of_mem_erase hc), h1, mul_div_mul_right _ _ hC0,
      mul_div_mul_right _ _ hC0]
  · rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hd hb),
      matchingSum_union symm (hd.mono_right (erase_subset b C))
      fun c hc d hd ↦ h c hc d (mem_of_mem_erase hd), h1, mul_div_mul_left _ _ hB0,
      mul_div_mul_left _ _ hB0]

/-- **Rows with links to at most two others**, for matching sums. -/
theorem pathBound_of_thin (thin : Thin e A) (hA : A.Nonempty) (hu : ∀ b, 2 < u b) :
    PathBound u e A := by
  refine thin.induction hA (fun b _ ↦ pathBound_singleton b (hu b))
    (fun b hb c hc hbc ↦ pathBound_pair thin.symm thin.nonneg hbc (hu b) (hu c) ?_)
    (fun n r hr hsub far ↦ pathBound_ring thin.symm hr far thin.nonneg (fun v ↦ ?_) hu)
    fun B _ C _ hd h hB hC ↦ hB.union thin.symm hd h hC
  · exact (single_le_sum (f := e b) (fun c _ ↦ thin.nonneg b c)
      (mem_erase.mpr ⟨hbc.symm, hc⟩)).trans (thin.mass b hb)
  · have h1 := (thin.mono hsub).mass (r v) (mem_image_of_mem r (mem_univ v))
    have hne : ∀ w, w ≠ v → r w ∈ (univ.image r).erase (r v) := fun w hw ↦
      mem_erase.mpr ⟨hr.ne hw, mem_image_of_mem r (mem_univ w)⟩
    have h2 := sum_neighbours thin.symm hr far (erase_subset (r v) (univ.image r))
      (notMem_erase _ _) fun _ ↦ 1
    have : Fact (1 < n + 3) := ⟨by lia⟩
    rw [ite_eq_left (hne _ (by simp)), ite_eq_left (hne _ (by simp))] at h2
    simp only [mul_one] at h2
    linarith

variable {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)}
  {m : (Σ r, L r) → ℝ} {z : R → ℝ}

/-- The inequality (6.4) for the rows in `A`, from the same inequality for matching sums. -/
theorem sum_sub_nonneg_of_pathBound (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (bound : ∀ B : Finset R, B.Nonempty → PathBound (fun r ↦ z r + 2) (link G m) B)
    (A : Finset R) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) := by
  have pos : ∀ B, 0 < matchingSum (fun r ↦ z r + 2) (link G m) B := by
    intro B
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [matchingSum_empty]
      exact one_pos
    · exact (bound B hB).pos
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  refine (bound A hA).sum_nonneg.trans (sum_le_sum fun i hi ↦ ?_)
  have h1 := matchingSum_mul_count_le hm (fun r ↦ (hz r).le) mass (fun B _ ↦ pos B) hi
  have hC := count_pos (G := G) hm hz (A.erase i)
  have hZ := count_pos (G := G) hm hz A
  have hzi := hz i
  have h2 := (div_le_div_iff₀ (pos (A.erase i)) hC).mpr h1
  have h3 := (div_le_div_iff₀ hZ (pos A)).mpr
    ((mul_comm _ _).trans_le (h1.trans_eq (mul_comm _ _)))
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ z i ^ 2 + 4 * z i)
  have e1 : (z i + 2) ^ 2 - 4 = z i ^ 2 + 4 * z i := by ring
  rw [e1]
  linarith

/-- **Rows linked to at most two others**: the inequality (6.4) for the rows in `A`. -/
theorem sum_sub_nonneg_of_two_links (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (two : ∀ b, #{c | link G m b c ≠ 0} ≤ 2) (A : Finset R) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) :=
  sum_sub_nonneg_of_pathBound hm hz mass (fun B hB ↦ pathBound_of_thin
    ((thin_link hm mass load two).mono (subset_univ B)) hB fun r ↦ by linarith [hz r]) A

end FreeLabel
