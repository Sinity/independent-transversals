module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear functions of the weights of a row

A linear function of weights is at least its value at a corner of the region of the weights.
-/

@[expose] public section

namespace ClearRows.Links

open Finset

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Weights of sum at most `r`: all weight is on one entry, or there is none. -/
lemma exists_single (t : Finset ι) (c v : ι → ℝ) {r : ℝ} (v0 : ∀ i ∈ t, 0 ≤ v i)
    (hr : ∑ i ∈ t, v i ≤ r) :
    0 ≤ ∑ i ∈ t, v i * c i ∨ ∃ i ∈ t, r * c i ≤ ∑ i ∈ t, v i * c i := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image c ht
  rcases le_or_gt 0 (c i) with h | h
  · exact .inl (sum_nonneg fun j hj ↦ mul_nonneg (v0 j hj) (h.trans (hmin j hj)))
  · refine .inr ⟨i, hi, ?_⟩
    calc r * c i ≤ (∑ j ∈ t, v j) * c i := mul_le_mul_of_nonpos_right hr h.le
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmin j hj) (v0 j hj)

/-- Weights at most `1 / 2` of sum at most `1`: at most two weights are `1 / 2`, the others are
zero. -/
lemma exists_corner (t : Finset ι) (c v : ι → ℝ) (v0 : ∀ i ∈ t, 0 ≤ v i)
    (v1 : ∀ i ∈ t, v i ≤ 1 / 2) (hv : ∑ i ∈ t, v i ≤ 1) :
    ∃ s ⊆ t, #s ≤ 2 ∧ ∑ i ∈ s, 1 / 2 * c i ≤ ∑ i ∈ t, v i * c i := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image c ht
  have h0 := v0 i hi
  have h1 := v1 i hi
  rw [← add_sum_erase _ _ hi] at hv ⊢
  have sub : ∀ j ∈ t.erase i, 0 ≤ v j := fun j hj ↦ v0 j (mem_of_mem_erase hj)
  rcases le_or_gt 0 (c i) with h | h
  · exact ⟨∅, empty_subset _, by simp, by
      simpa using add_nonneg (mul_nonneg h0 h) (sum_nonneg fun j hj ↦
        mul_nonneg (sub j hj) (h.trans (hmin j (mem_of_mem_erase hj))))⟩
  rcases exists_single (t.erase i) c v (r := 1 - v i) sub (by linarith) with h2 | ⟨j, hj, h2⟩
  · refine ⟨{i}, by simpa using hi, by simp, ?_⟩
    rw [sum_singleton]
    nlinarith
  · have hij := hmin j (mem_of_mem_erase hj)
    refine ⟨{i, j}, insert_subset hi (by simpa using mem_of_mem_erase hj), card_le_two, ?_⟩
    rw [sum_pair (ne_of_mem_erase hj).symm]
    nlinarith

/-- As `exists_corner`, with one more entry of weight `σ ≤ 1` and coefficient `d`. -/
lemma exists_corner_add (t : Finset ι) (c v : ι → ℝ) {d σ : ℝ} (σ0 : 0 ≤ σ)
    (v0 : ∀ i ∈ t, 0 ≤ v i) (v1 : ∀ i ∈ t, v i ≤ 1 / 2) (hv : σ + ∑ i ∈ t, v i ≤ 1) :
    (1 / 2 < σ ∧ d ≤ σ * d + ∑ i ∈ t, v i * c i) ∨
      (∃ i ∈ t, 1 / 2 * d + 1 / 2 * c i ≤ σ * d + ∑ i ∈ t, v i * c i) ∨
      1 / 2 * d ≤ σ * d + ∑ i ∈ t, v i * c i ∨
      ∃ s ⊆ t, #s ≤ 2 ∧ ∑ i ∈ s, 1 / 2 * c i ≤ σ * d + ∑ i ∈ t, v i * c i := by
  have hv0 := sum_nonneg v0
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨s, h1, h2, h3⟩ := exists_corner t c v v0 v1 (by linarith)
    exact .inr (.inr (.inr ⟨s, h1, h2, h3.trans (le_add_of_nonneg_left (mul_nonneg σ0 hd))⟩))
  -- If the rest is at least `(1 - σ) * d`, the additional entry is enough.
  have small (h : 0 ≤ ∑ i ∈ t, v i * c i) : (1 / 2 < σ ∧ d ≤ σ * d + ∑ i ∈ t, v i * c i) ∨
      1 / 2 * d ≤ σ * d + ∑ i ∈ t, v i * c i := by
    rcases le_or_gt σ (1 / 2) with hσ | hσ
    · exact .inr (by nlinarith)
    · exact .inl ⟨hσ, by nlinarith⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rcases small (by simp) with h | h
    exacts [.inl h, .inr (.inr (.inl h))]
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image c ht
  rcases le_or_gt 0 (c i) with hc | hc
  · rcases small (sum_nonneg fun j hj ↦ mul_nonneg (v0 j hj) (hc.trans (hmin j hj))) with h | h
    exacts [.inl h, .inr (.inr (.inl h))]
  rcases le_or_gt d (c i) with hdc | hdc
  · have h : (1 - σ) * c i ≤ ∑ i ∈ t, v i * c i := by
      calc (1 - σ) * c i ≤ (∑ j ∈ t, v j) * c i :=
            mul_le_mul_of_nonpos_right (by linarith) hc.le
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmin j hj) (v0 j hj)
    rcases le_or_gt σ (1 / 2) with hσ | hσ
    · exact .inr (.inl ⟨i, hi, by nlinarith⟩)
    · exact .inl ⟨hσ, by nlinarith⟩
  have h0 := v0 i hi
  have h1 := v1 i hi
  rw [← add_sum_erase _ _ hi] at hv
  rw [← add_sum_erase t (fun i ↦ v i * c i) hi]
  rcases exists_single (t.erase i) c v (r := 1 - σ - v i)
    (fun j hj ↦ v0 j (mem_of_mem_erase hj)) (by linarith) with h | ⟨j, hj, h⟩
  · have hσ : σ ≤ 1 - v i := by
      have := sum_nonneg fun j hj ↦ v0 j (mem_of_mem_erase (a := i) hj)
      linarith
    exact .inr (.inl ⟨i, hi, by nlinarith⟩)
  have hj' := mem_of_mem_erase hj
  have hij := hmin j hj'
  have hr : 0 ≤ 1 - σ - v i := by
    have := sum_nonneg fun j hj ↦ v0 j (mem_of_mem_erase (a := i) hj)
    linarith
  rcases le_or_gt d (c j) with hd' | hd'
  · exact .inr (.inl ⟨i, hi, by nlinarith⟩)
  · refine .inr (.inr (.inr ⟨{i, j}, insert_subset hi (by simpa using hj'), card_le_two, ?_⟩))
    rw [sum_pair (ne_of_mem_erase hj).symm]
    nlinarith

end ClearRows.Links
