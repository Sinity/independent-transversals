import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Basic

open Finset
namespace NTCoeff

variable {ι : Type*} [DecidableEq ι]

noncomputable def coeff (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard j, (∏ i ∈ A, u i) * W A

/-- Count a pointed set either before or after erasing its point. -/
theorem pointed (s : Finset ι) (j : ℕ) (f : Finset ι → ℝ) :
    ((j : ℝ) + 1) * (∑ B ∈ s.powersetCard (j+1), f B) =
      ∑ A ∈ s.powersetCard j, ∑ i ∈ s \ A, f (insert i A) := by
  trans ∑ B ∈ s.powersetCard (j+1), ∑ _i ∈ B, f B
  · rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hB).2, Nat.cast_add, Nat.cast_one]
  rw [sum_sigma' (σ := fun _ => ι), sum_sigma' (σ := fun _ => ι)]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B,i⟩ hp
    obtain ⟨hB, hi⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset i B).trans hs, by
      change (B.erase i).card = j
      rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs hi, notMem_erase i B⟩⟩
  · rintro ⟨A,i⟩ hp
    obtain ⟨hA, hi⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨his,hia⟩ := mem_sdiff.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset his hs, by
      change (insert i A).card = j + 1
      rw [card_insert_of_notMem hia, hc]⟩, mem_insert_self i A⟩
  · rintro ⟨B,i⟩ hp
    have hi : i ∈ B := (mem_sigma.mp hp).2
    simp only [insert_erase hi]
  · rintro ⟨A,i⟩ hp
    have hi : i ∉ A := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp only [erase_insert hi]
  · rintro ⟨B,i⟩ hp
    have hi : i ∈ B := (mem_sigma.mp hp).2
    simp only [insert_erase hi]

variable {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {L : ℝ}

omit [DecidableEq ι] in
theorem coeff_nonneg (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ A ⊆ s, 0 ≤ W A) (j : ℕ) :
    0 ≤ coeff s u W j := by
  refine sum_nonneg fun A hA => ?_
  have hs := (mem_powersetCard.mp hA).1
  exact mul_nonneg (prod_nonneg fun i hi => hu i (hs hi)) (hw A hs)

/-- Uncapped contraction, including levels beyond the size of the ground set. -/
theorem contraction (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (hw : ∀ A ⊆ s, 0 ≤ W A) (hL : 0 ≤ L)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ L * W A) (j : ℕ) :
    ((j : ℝ) + 1) * coeff s u W (j+1) ≤ L * coeff s u W j := by
  unfold coeff
  rw [pointed, mul_sum]
  refine sum_le_sum fun A hA => ?_
  have hs := (mem_powersetCard.mp hA).1
  have hp : 0 ≤ ∏ i ∈ A, u i := prod_nonneg fun i hi => hu i (hs hi)
  have hr : ∑ i ∈ s \ A, u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hu i hi)).trans hm
  calc
    _ ≤ ∑ i ∈ s \ A, u i * (L * ((∏ k ∈ A, u k) * W A)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨his, hia⟩ := mem_sdiff.mp hi
      rw [prod_insert hia]
      exact (mul_le_mul_of_nonneg_left (hd A hs i his hia)
        (mul_nonneg (hu i his) hp)).trans_eq (by ac_rfl)
    _ = (∑ i ∈ s \ A, u i) * (L * ((∏ k ∈ A, u k) * W A)) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hL (mul_nonneg hp (hw A hs))) hr

/-- The nonnegative decreasing multiplier for the uncapped sign sums. -/
theorem factorial_descent (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (hw : ∀ A ⊆ s, 0 ≤ W A) (hL : 0 < L)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ L * W A) (j : ℕ) :
    0 ≤ coeff s u W j * j.factorial / L^j ∧
    coeff s u W (j+1) * (j+1).factorial / L^(j+1) ≤ coeff s u W j * j.factorial / L^j := by
  have hf : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  refine ⟨div_nonneg (mul_nonneg (coeff_nonneg hu hw j) hf) (pow_pos hL j).le, ?_⟩
  apply (div_le_div_iff₀ (pow_pos hL _) (pow_pos hL _)).mpr
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  calc
    _ = (((j : ℝ) + 1) * coeff s u W (j+1)) * (j.factorial * L^j) := by ac_rfl
    _ ≤ (L * coeff s u W j) * (j.factorial * L^j) :=
      mul_le_mul_of_nonneg_right (contraction hu hm hw hL.le hd j)
        (mul_nonneg hf (pow_pos hL j).le)
    _ = _ := by ac_rfl

omit [DecidableEq ι] in
/-- At unit mass and saturated deletion the first step is sharp. -/
theorem singleton_sharp (i : ι) (L : ℝ) :
    coeff {i} (fun _ => 1) (fun A => L ^ A.card) 1 =
    L * coeff {i} (fun _ => 1) (fun A => L ^ A.card) 0 := by
  have h : powersetCard 1 ({i} : Finset ι) = {{i}} := by
    simpa only [card_singleton] using powersetCard_self ({i} : Finset ι)
  simp [coeff, h]

end NTCoeff
