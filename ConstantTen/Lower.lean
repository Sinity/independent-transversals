module

public import ConstantTen.Local

@[expose] public section

/-! # The total weight of all local steps is large -/

namespace ConstantTen

open Finset Function

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)}

noncomputable section

/-- The label is blocked by an unfinished row. -/
def hit (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (D : Finset ι) (X : ι → κ) (v : ι × κ) :
    ℝ := if bl G X v ⊆ Dᶜ then 0 else 1

/-- The total weight of the steps that install `u`, for the last of the three rules. -/
def allSteps (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (D : Finset ι) (X : ι → κ)
    (u : ι × κ) : ℝ :=
  3 * direct G X u + single G D X (singleWeight G d) u + fork G d D X u +
    single G D X (fun _ _ ↦ 1 / (d : ℝ)) u + chain G d D X u

omit [DecidableEq κ] in
theorem sum_finished (f : ι × κ → ℝ) :
    ∑ j, (if j ∈ D then 0 else ∑ b, f (j, b)) = ∑ v with v.1 ∉ D, f v := by
  rw [sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ D <;> simp [hj]

namespace Closed

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
/-- Every row is charged by at most `d` labels. -/
theorem sum_bl_le (S : Finset (ι × κ)) {ψ : ι → ℝ} (hψ : ∀ j, 0 ≤ ψ j) :
    ∑ u ∈ S, ∑ j ∈ bl G X u, ψ j ≤ d * ∑ j, ψ j := by
  calc
    _ ≤ ∑ u, ∑ j ∈ bl G X u, ψ j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sum_nonneg fun j _ ↦ hψ j
    _ = ∑ u, ∑ j, if j ∈ bl G X u then ψ j else 0 := by simp only [sum_ite_mem, univ_inter]
    _ = ∑ j, (#{u | j ∈ bl G X u} : ℝ) * ψ j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ j, (d : ℝ) * ψ j := by
      gcongr with j
      · exact hψ j
      · exact h.blocked_le X j
    _ = _ := (mul_sum ..).symm

omit [DecidableEq κ] in
theorem sum_card_bl : ∑ v, (#(bl G X v) : ℝ) ≤ d * Fintype.card ι := by
  simpa using h.sum_bl_le (X := X) univ (ψ := fun _ ↦ 1) fun _ ↦ zero_le_one

omit [DecidableEq κ] in
theorem sum_hit : ∑ v, hit G D X v ≤ d * #D := by
  have h1 := h.sum_bl_le (X := X) univ (ψ := fun j ↦ if j ∈ D then 1 else 0)
    fun _ ↦ by split_ifs <;> norm_num
  have h2 : ∑ j, (if j ∈ D then (1 : ℝ) else 0) = #D := by simp
  rw [h2] at h1
  refine le_trans (sum_le_sum fun v _ ↦ ?_) h1
  have h0 (j) (_ : j ∈ bl G X v) : (0 : ℝ) ≤ if j ∈ D then 1 else 0 := by split_ifs <;> norm_num
  unfold hit
  split_ifs with hv
  · exact sum_nonneg h0
  · obtain ⟨j, hj, hjD⟩ := not_subset.1 hv
    refine le_trans ?_ (single_le_sum h0 hj)
    rw [ite_eq_left (by simpa using hjD)]

omit [DecidableEq κ] in
theorem card_unfinished : (∑ v : ι × κ with v.1 ∈ D, (1 : ℝ)) = 2 * d * #D := by
  rw [sum_filter, Fintype.sum_prod_type]
  have row (i : ι) : (∑ _a : κ, if i ∈ D then (1 : ℝ) else 0) = 2 * d * if i ∈ D then 1 else 0 := by
    split_ifs <;> simp [h.size]
  simp only [row, ← mul_sum]
  simp

omit [DecidableEq κ] in
theorem direct_sum_ge :
    (2 * #D - Fintype.card ι : ℝ) * d ≤ ∑ u with u.1 ∈ D, direct G X u := by
  have point (u : ι × κ) : 1 - (#(bl G X u) : ℝ) ≤ direct G X u := by
    unfold direct
    split_ifs with hu
    · simp
    · have : (1 : ℝ) ≤ #(bl G X u) := by
        exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hu)
      linarith
  have h1 := sum_le_sum fun u (_ : u ∈ ({u | u.1 ∈ D} : Finset (ι × κ))) ↦ point u
  rw [sum_sub_distrib, h.card_unfinished] at h1
  have h2 : ∑ u with u.1 ∈ D, (#(bl G X u) : ℝ) ≤ ∑ u, (#(bl G X u) : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
  linarith [h.sum_card_bl (X := X)]

omit [DecidableEq κ] h in
/-- The charges of the unfinished rows to the blocked labels of the finished ones. -/
theorem sum_lost : ∑ j, lost G D X j = ∑ v with v.1 ∉ D, (if bl G X v = ∅ then (0 : ℝ) else 1) :=
  sum_finished fun v ↦ if bl G X v = ∅ then (0 : ℝ) else 1

theorem single_sum_ge :
    (3 * #D - Fintype.card ι : ℝ) * d ≤
      ∑ u with u.1 ∈ D, (2 * direct G X u + single G D X (fun _ _ ↦ 1 / (d : ℝ)) u) := by
  have hd := h.d_pos
  have hs (u) := single_nonneg (G := G) (D := D) (X := X) (φ := fun _ _ ↦ 1 / (d : ℝ))
    (fun _ _ ↦ by positivity) u
  have point (u : ι × κ) : 2 - (#(bl G X u) : ℝ) - hit G D X u - charge G D X u / d ≤
      2 * direct G X u + single G D X (fun _ _ ↦ 1 / (d : ℝ)) u := by
    have c0 : 0 ≤ charge G D X u / d := div_nonneg (charge_nonneg _) hd.le
    unfold direct hit
    by_cases h0 : bl G X u = ∅
    · rw [ite_eq_left h0, ite_eq_left (by simp [h0])]
      linarith [hs u, Nat.cast_nonneg (α := ℝ) #(bl G X u)]
    rw [ite_eq_right h0]
    by_cases h1 : bl G X u ⊆ Dᶜ
    · rw [ite_eq_left h1]
      rcases Nat.lt_or_ge 1 #(bl G X u) with h2 | h2
      · have : (2 : ℝ) ≤ #(bl G X u) := by exact_mod_cast h2
        linarith [hs u]
      · obtain ⟨j, hj⟩ := card_eq_one.1
          (le_antisymm h2 (card_pos.2 (ne_empty_iff_nonempty.1 h0)))
        have := h.single_one_ge (D := D) (by simpa using h1 (hj ▸ mem_singleton_self j)) hj
        simp only [charge, hj, sum_singleton, card_singleton, Nat.cast_one] at *
        linarith
    · have : (1 : ℝ) ≤ #(bl G X u) := by
        exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 h0)
      rw [ite_eq_right h1]
      linarith [hs u]
  have h1 := sum_le_sum fun u (_ : u ∈ ({u | u.1 ∈ D} : Finset (ι × κ))) ↦ point u
  refine le_trans ?_ h1
  have e2 : ∑ u : ι × κ with u.1 ∈ D, (2 : ℝ) = 2 * (2 * d * #D) := by
    rw [← h.card_unfinished, mul_sum, mul_one]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, e2, ← sum_div]
  have a1 : ∑ u with u.1 ∈ D, hit G D X u ≤ ∑ u, hit G D X u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
      unfold hit; split_ifs <;> norm_num
  have a2 : (∑ u with u.1 ∈ D, charge G D X u) / d ≤ ∑ j, lost G D X j := by
    rw [div_le_iff₀' hd]
    exact h.sum_bl_le _ lost_nonneg
  have a3 : ∑ j, lost G D X j ≤ ∑ v with v.1 ∉ D, (#(bl G X v) : ℝ) := by
    rw [sum_lost]
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs with hv
    · exact Nat.cast_nonneg _
    · exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hv)
  have a4 := sum_filter_add_sum_filter_not univ (fun v : ι × κ ↦ v.1 ∈ D)
    fun v ↦ (#(bl G X v) : ℝ)
  linarith [h.sum_card_bl (X := X), h.sum_hit (D := D) (X := X)]

theorem allSteps_ge (u : ι × κ) :
    3 - (#(bl G X u) : ℝ) - 2 * hit G D X u - charge G D X u / d -
        (∑ j ∈ bl G X u, (rowWaste G D X j / d + rowCharge G D X j / d ^ 2)) ≤
      allSteps G d D X u := by
  have hd := h.d_pos
  have s1 := single_nonneg (G := G) (D := D) (X := X) h.singleWeight_nonneg u
  have s2 := single_nonneg (G := G) (D := D) (X := X) (φ := fun _ _ ↦ 1 / (d : ℝ))
    (fun _ _ ↦ by positivity) u
  have s3 := h.fork_nonneg (D := D) (X := X) u
  have s4 := chain_nonneg (G := G) (d := d) (D := D) (X := X) u
  have c0 : 0 ≤ charge G D X u / d := div_nonneg (charge_nonneg _) hd.le
  have c1 : 0 ≤ ∑ j ∈ bl G X u, (rowWaste G D X j / d + rowCharge G D X j / d ^ 2) :=
    sum_nonneg fun j _ ↦ add_nonneg (div_nonneg (rowWaste_nonneg _) hd.le)
      (div_nonneg (rowCharge_nonneg _) (by positivity))
  unfold allSteps direct hit
  by_cases h0 : bl G X u = ∅
  · rw [ite_eq_left h0, ite_eq_left (by simp [h0])]
    linarith [Nat.cast_nonneg (α := ℝ) #(bl G X u)]
  rw [ite_eq_right h0]
  have n1 : 1 ≤ #(bl G X u) := card_pos.2 (ne_empty_iff_nonempty.1 h0)
  by_cases h1 : bl G X u ⊆ Dᶜ
  swap
  · have : (1 : ℝ) ≤ #(bl G X u) := by exact_mod_cast n1
    rw [ite_eq_right h1]
    linarith
  rw [ite_eq_left h1]
  rcases Nat.lt_or_ge 2 #(bl G X u) with h3 | h3
  · have : (3 : ℝ) ≤ #(bl G X u) := by exact_mod_cast h3
    linarith
  rcases Nat.lt_or_ge 1 #(bl G X u) with h2 | h2
  · obtain ⟨j, k, hjk, hu⟩ := card_eq_two.1 (le_antisymm h3 h2)
    have hj : j ∉ D := by simpa using h1 (hu ▸ mem_insert_self _ _)
    have hk : k ∉ D := by simpa using h1 (hu ▸ mem_insert_of_mem (mem_singleton_self _))
    have := h.fork_ge hj hk hjk hu
    have e1 : charge G D X u = lost G D X j + lost G D X k := by
      rw [charge, hu, sum_pair hjk]
    have e2 : (#(bl G X u) : ℝ) = 2 := by rw [hu, card_pair hjk]; norm_num
    rw [e1] at c0 ⊢
    rw [e2]
    linarith
  · obtain ⟨j, hu⟩ := card_eq_one.1 (le_antisymm h2 n1)
    have hj : j ∉ D := by simpa using h1 (hu ▸ mem_singleton_self _)
    have a1 := h.single_weight_ge hj hu
    have a2 := h.chain_ge hj hu
    simp only [charge, hu, sum_singleton, card_singleton, Nat.cast_one] at *
    linarith

theorem allSteps_sum_ge :
    (4 * #D - Fintype.card ι : ℝ) * d ≤ ∑ u with u.1 ∈ D, allSteps G d D X u := by
  have hd := h.d_pos
  refine le_trans ?_ (sum_le_sum fun u _ ↦ h.allSteps_ge u)
  have e2 : ∑ u : ι × κ with u.1 ∈ D, (3 : ℝ) = 3 * (2 * d * #D) := by
    rw [← h.card_unfinished, mul_sum, mul_one]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, e2, ← sum_div, ← mul_sum]
  have b1 := h.sum_bl_le (X := X) {u | u.1 ∈ D}
    (ψ := fun j ↦ rowWaste G D X j / d + rowCharge G D X j / d ^ 2) fun j ↦
      add_nonneg (div_nonneg (rowWaste_nonneg _) hd.le)
        (div_nonneg (rowCharge_nonneg _) (by positivity))
  have b2 : d * ∑ j, (rowWaste G D X j / d + rowCharge G D X j / d ^ 2) =
      ∑ j, rowWaste G D X j + (∑ j, rowCharge G D X j) / d := by
    rw [sum_add_distrib, ← sum_div, ← sum_div]
    field_simp
  have b3 : ∑ j, rowWaste G D X j = ∑ v with v.1 ∉ D, waste G D X v := sum_finished _
  have b4 : ∑ j, rowCharge G D X j = ∑ v with v.1 ∉ D, charge G D X v := sum_finished _
  have b5 : ∑ v with v.1 ∈ D, charge G D X v + ∑ v with v.1 ∉ D, charge G D X v ≤
      d * ∑ j, lost G D X j := by
    rw [sum_filter_add_sum_filter_not]
    exact h.sum_bl_le _ lost_nonneg
  have b6 : (∑ v with v.1 ∈ D, charge G D X v) / d + (∑ v with v.1 ∉ D, charge G D X v) / d ≤
      ∑ j, lost G D X j := by rwa [← add_div, div_le_iff₀' hd]
  have b7 : ∑ v with v.1 ∉ D, waste G D X v + ∑ j, lost G D X j =
      ∑ v with v.1 ∉ D, hit G D X v + ∑ v with v.1 ∉ D, (#(bl G X v) : ℝ) := by
    rw [sum_lost, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold waste hit
    ring
  have a4 := sum_filter_add_sum_filter_not univ (fun v : ι × κ ↦ v.1 ∈ D)
    fun v ↦ (#(bl G X v) : ℝ)
  have a5 := sum_filter_add_sum_filter_not univ (fun v : ι × κ ↦ v.1 ∈ D) (hit G D X)
  have a6 : 0 ≤ ∑ v with v.1 ∉ D, hit G D X v :=
    sum_nonneg fun _ _ ↦ by unfold hit; split_ifs <;> norm_num
  rw [b2, b3, b4] at b1
  linarith [h.sum_card_bl (X := X), h.sum_hit (D := D) (X := X)]

end Closed

end

end ConstantTen
