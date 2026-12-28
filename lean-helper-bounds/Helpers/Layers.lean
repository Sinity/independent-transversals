import MoreTransversals.Tilt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Averaging over a threshold, and the potential after several changes
-/

namespace Helpers

open Finset Function MeasureTheory
open Potential

/-- The average of `f` over the thresholds in `(0, g]`, times `g`, is at most `C`. -/
def Avg (g : ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  IntegrableOn f (Set.Ioc 0 g) ∧ ∫ θ in Set.Ioc 0 g, f θ ≤ C

theorem Avg.add {g C C' : ℝ} {f f' : ℝ → ℝ} (h : Avg g f C) (h' : Avg g f' C') :
    Avg g (fun θ ↦ f θ + f' θ) (C + C') := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1]
  exact add_le_add h.2 h'.2

theorem Avg.sum {K : Type*} (S : Finset K) {g : ℝ} {C : K → ℝ} {f : K → ℝ → ℝ}
    (h : ∀ k ∈ S, Avg g (f k) (C k)) : Avg g (fun θ ↦ ∑ k ∈ S, f k θ) (∑ k ∈ S, C k) := by
  refine ⟨integrable_finsetSum _ fun k hk ↦ (h k hk).1, ?_⟩
  rw [integral_finsetSum _ fun k hk ↦ (h k hk).1]
  exact sum_le_sum fun k hk ↦ (h k hk).2

theorem Avg.mul {g C c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (h : Avg g f C) :
    Avg g (fun θ ↦ c * f θ) (c * C) := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hc

/-- A term that is present for the thresholds between `lo` and `hi`. -/
theorem Avg.ind {g lo hi len : ℝ} (h0 : 0 ≤ len) (h : hi - lo ≤ len) :
    Avg g (fun θ ↦ if lo < θ ∧ θ ≤ hi then 1 else 0) len := by
  have e : (fun θ : ℝ ↦ if lo < θ ∧ θ ≤ hi then (1 : ℝ) else 0) =
      (Set.Ioc lo hi).indicator fun _ ↦ 1 := by
    funext θ
    simp [Set.indicator, Set.mem_Ioc]
  have fin : volume (Set.Ioc (0 : ℝ) g) ≠ ⊤ := by simp
  rw [e]
  refine ⟨(integrableOn_const fin).indicator measurableSet_Ioc, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  calc
    _ ≤ volume.real (Set.Ioc lo hi) := measureReal_mono Set.inter_subset_right (by simp)
    _ = max (hi - lo) 0 := by rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']
    _ ≤ _ := max_le h h0

theorem Avg.le {g W C : ℝ} {f : ℝ → ℝ} (hg : 0 ≤ g) (h : Avg g f C)
    (hW : ∀ θ, 0 < θ → θ ≤ g → W ≤ f θ) : W * g ≤ C := by
  have fin : volume (Set.Ioc (0 : ℝ) g) ≠ ⊤ := by simp
  have h1 : ∫ _θ in Set.Ioc (0 : ℝ) g, W ≤ ∫ θ in Set.Ioc (0 : ℝ) g, f θ :=
    setIntegral_mono_on (integrableOn_const fin) h.1 measurableSet_Ioc fun θ hθ ↦ hW θ hθ.1 hθ.2
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hg, mul_comm] at h1
  exact h1.trans h.2

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {s : ℝ} {X τ : ι → κ}

/-- The bonus of a label for the target `τ`. -/
def bon (s : ℝ) (τ : ι → κ) (v : ι × κ) : ℝ := if v.2 = τ v.1 then s else 0

/-- The factor of a new label. -/
def fac (s : ℝ) (τ : ι → κ) (v : ι × κ) : ℝ := 1 + bon s τ v

/-- The agreement without one row. -/
def low (s : ℝ) (X τ : ι → κ) (i : ι) : ℝ := agr s (univ.erase i) X τ

/-- The charge of a new label. -/
def chg (s : ℝ) (X τ : ι → κ) (v : ι × κ) : ℝ := low s X τ v.1 * bon s τ v

omit [Fintype ι] [DecidableEq ι] in
theorem bon_nonneg (hs : 0 ≤ s) (v : ι × κ) : 0 ≤ bon s τ v := by
  unfold bon; split_ifs <;> [exact hs; rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem one_le_fac (hs : 0 ≤ s) (v : ι × κ) : 1 ≤ fac s τ v := by
  unfold fac; linarith [bon_nonneg (τ := τ) hs v]

theorem low_nonneg (hs : 0 ≤ s) (i : ι) : 0 ≤ low s X τ i := agr_nonneg hs

theorem chg_nonneg (hs : 0 ≤ s) (v : ι × κ) : 0 ≤ chg s X τ v :=
  mul_nonneg (low_nonneg hs _) (bon_nonneg hs _)

omit [Fintype ι] in
theorem agr_sub (hs : 0 ≤ s) {S T : Finset ι} (h : S ⊆ T) : agr s S X τ ≤ agr s T X τ := by
  unfold agr
  refine prod_le_prod_of_subset_of_one_le₀ h (fun i _ ↦ ?_) fun i _ _ ↦ ?_ <;>
    split_ifs <;> linarith

omit [Fintype ι] in
theorem agr_write {S : Finset ι} {j : ι} (hj : j ∈ S) (b : κ) :
    agr s S (update X j b) τ = fac s τ (j, b) * agr s (S.erase j) X τ := by
  rw [agr, ← mul_prod_erase S _ hj, update_self]
  congr 1
  · simp only [fac, bon]; split_ifs <;> simp
  · exact prod_congr rfl fun k hk ↦ by rw [update_of_ne (ne_of_mem_erase hk)]

/-- One changed label. -/
theorem agr_one (u : ι × κ) : agr s univ (update X u.1 u.2) τ =
    low s X τ u.1 + chg s X τ u := by
  rw [agr_write (mem_univ _), fac, low, chg, low]
  ring

/-- Two changed labels. -/
theorem agr_two (hs : 0 ≤ s) (u v : ι × κ) (h : v.1 ≠ u.1) :
    agr s univ (update (update X v.1 v.2) u.1 u.2) τ ≤
      low s X τ u.1 + chg s X τ u * fac s τ v + chg s X τ v := by
  rw [agr_write (mem_univ _), agr_write (mem_erase.2 ⟨h, mem_univ _⟩)]
  have h1 : agr s ((univ.erase u.1).erase v.1) X τ ≤ low s X τ u.1 := agr_sub hs (erase_subset _ _)
  have h2 : agr s ((univ.erase u.1).erase v.1) X τ ≤ low s X τ v.1 :=
    agr_sub hs (by rw [erase_right_comm]; exact erase_subset _ _)
  have b1 := bon_nonneg (τ := τ) hs u
  have b2 := bon_nonneg (τ := τ) hs v
  simp only [chg, fac]
  generalize agr s ((univ.erase u.1).erase v.1) X τ = O at *
  have p1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg b1 (by linarith : 0 ≤ 1 + bon s τ v))
  have p2 := mul_le_mul_of_nonneg_right h2 b2
  linarith

/-- Three changed labels. -/
theorem agr_three (hs : 0 ≤ s) (u v w : ι × κ) (h1 : v.1 ≠ u.1) (h2 : w.1 ≠ u.1)
    (h3 : w.1 ≠ v.1) :
    agr s univ (update (update (update X w.1 w.2) v.1 v.2) u.1 u.2) τ ≤
      low s X τ u.1 + chg s X τ u * (fac s τ v * fac s τ w) + chg s X τ v * fac s τ w +
        chg s X τ w := by
  rw [agr_write (mem_univ _), agr_write (mem_erase.2 ⟨h1, mem_univ _⟩),
    agr_write (mem_erase.2 ⟨h3, mem_erase.2 ⟨h2, mem_univ _⟩⟩)]
  have sub (i : ι) (hi : i = u.1 ∨ i = v.1 ∨ i = w.1) :
      agr s (((univ.erase u.1).erase v.1).erase w.1) X τ ≤ low s X τ i :=
    agr_sub hs fun k hk ↦ by
      simp only [mem_erase, mem_univ, and_true] at hk ⊢
      rcases hi with rfl | rfl | rfl <;> tauto
  have o1 := sub u.1 (by simp)
  have o2 := sub v.1 (by simp)
  have o3 := sub w.1 (by simp)
  have b1 := bon_nonneg (τ := τ) hs u
  have b2 := bon_nonneg (τ := τ) hs v
  have b3 := bon_nonneg (τ := τ) hs w
  simp only [chg, fac]
  generalize agr s (((univ.erase u.1).erase v.1).erase w.1) X τ = O at *
  have p1 := mul_le_mul_of_nonneg_right o1 (mul_nonneg b1 (mul_nonneg
    (by linarith : 0 ≤ 1 + bon s τ v) (by linarith : 0 ≤ 1 + bon s τ w)))
  have p2 := mul_le_mul_of_nonneg_right o2 (mul_nonneg b2 (by linarith : 0 ≤ 1 + bon s τ w))
  have p3 := mul_le_mul_of_nonneg_right o3 b3
  linarith

/-- Four changed labels. -/
theorem agr_four (hs : 0 ≤ s) (u v w z : ι × κ) (h1 : v.1 ≠ u.1) (h2 : w.1 ≠ u.1)
    (h3 : w.1 ≠ v.1) (h4 : z.1 ≠ u.1) (h5 : z.1 ≠ v.1) (h6 : z.1 ≠ w.1) :
    agr s univ (update (update (update (update X z.1 z.2) w.1 w.2) v.1 v.2) u.1 u.2) τ ≤
      low s X τ u.1 + chg s X τ u * (fac s τ v * (fac s τ w * fac s τ z)) +
        chg s X τ v * (fac s τ w * fac s τ z) + chg s X τ w * fac s τ z + chg s X τ z := by
  rw [agr_write (mem_univ _), agr_write (mem_erase.2 ⟨h1, mem_univ _⟩),
    agr_write (mem_erase.2 ⟨h3, mem_erase.2 ⟨h2, mem_univ _⟩⟩),
    agr_write (mem_erase.2 ⟨h6, mem_erase.2 ⟨h5, mem_erase.2 ⟨h4, mem_univ _⟩⟩⟩)]
  have sub (i : ι) (hi : i = u.1 ∨ i = v.1 ∨ i = w.1 ∨ i = z.1) :
      agr s ((((univ.erase u.1).erase v.1).erase w.1).erase z.1) X τ ≤ low s X τ i :=
    agr_sub hs fun k hk ↦ by
      simp only [mem_erase, mem_univ, and_true] at hk ⊢
      rcases hi with rfl | rfl | rfl | rfl <;> tauto
  have o1 := sub u.1 (by simp)
  have o2 := sub v.1 (by simp)
  have o3 := sub w.1 (by simp)
  have o4 := sub z.1 (by simp)
  have b1 := bon_nonneg (τ := τ) hs u
  have b2 := bon_nonneg (τ := τ) hs v
  have b3 := bon_nonneg (τ := τ) hs w
  have b4 := bon_nonneg (τ := τ) hs z
  simp only [chg, fac]
  generalize agr s ((((univ.erase u.1).erase v.1).erase w.1).erase z.1) X τ = O at *
  have f2 : 0 ≤ 1 + bon s τ v := by linarith
  have f3 : 0 ≤ 1 + bon s τ w := by linarith
  have f4 : 0 ≤ 1 + bon s τ z := by linarith
  have p1 := mul_le_mul_of_nonneg_right o1 (mul_nonneg b1 (mul_nonneg f2 (mul_nonneg f3 f4)))
  have p2 := mul_le_mul_of_nonneg_right o2 (mul_nonneg b2 (mul_nonneg f3 f4))
  have p3 := mul_le_mul_of_nonneg_right o3 (mul_nonneg b3 f4)
  have p4 := mul_le_mul_of_nonneg_right o4 b4
  linarith

end

end Helpers
