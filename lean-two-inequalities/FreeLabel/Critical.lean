module

public import FreeLabel.Criterion
import FreeLabel.Haxell
import FreeLabel.Minimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Points where all rows are equally good

For the comparison with an infinite path it is enough to look at the points `z` where every row has
exactly the quotient of the path. The logarithm of the count minus the sum of the values
`log (root (z r))` has a minimum on every cube `0 ≤ z r ≤ T`. If the minimum is negative and `T` is
large, it is not on the boundary, so all partial derivatives are `0` there.
-/

public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

theorem one_add_sqrt_le_root {t : ℝ} (ht : 0 ≤ t) : 1 + √t ≤ root t := by
  have h : 2 * √t ≤ √(t ^ 2 + 4 * t) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt ht]
    nlinarith
  unfold root
  linarith

/-- The function `log (root t)` grows faster at `0` than every linear function. -/
theorem exists_linear_lt_log_root {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ t, 0 < t ∧ t < T ∧ c * t < Real.log (root t) := by
  set s := min (1 / 2) (min (1 / (4 * c)) (T / 2)) with hs
  have hs0 : 0 < s := by positivity
  have h1 : s ≤ 1 / 2 := min_le_left _ _
  have h2 : s ≤ 1 / (4 * c) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : s ≤ T / 2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  have h4 := one_add_sqrt_le_root (sq_nonneg s)
  rw [Real.sqrt_sq hs0.le] at h4
  have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + s)
  have h6 : s / 2 ≤ 1 - (1 + s)⁻¹ := by
    have : 1 - (1 + s)⁻¹ = s / (1 + s) := by
      field_simp
      ring
    rw [this]
    exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith)
  have h7 := Real.log_le_log (by linarith) h4
  nlinarith

/-- **One kind of point is enough.** If no set of rows has a point at which all rows have the
quotient of an infinite path and the count is below the bound, the bound holds. -/
theorem sum_log_root_le_of_critical (hm : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, 0 ≤ z r) → (∀ r ∈ A, 0 < z r) →
      (∀ i ∈ A, count G m z A / count G m z (A.erase i) = √(z i ^ 2 + 4 * z i)) →
        ∑ r ∈ A, Real.log (root (z r)) ≤ Real.log (count G m z A))
    (A : Finset R) (hz : ∀ r, 0 ≤ z r) :
    ∑ r ∈ A, Real.log (root (z r)) ≤ Real.log (count G m z A) := by
  induction A using Finset.strongInduction generalizing z with
  | H A ih =>
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [count_empty]
  have hpos : ∀ B : Finset R, ∀ w : R → ℝ, (∀ r, 0 ≤ w r) → 0 < count G m w B := fun B w hw ↦
    count_pos_of_nonneg hm mass load hw B
  set F : (R → ℝ) → ℝ := fun w ↦ Real.log (count G m w A) - ∑ r ∈ A, Real.log (root (w r)) with hF
  suffices h0 : 0 ≤ F z by simpa [hF] using h0
  by_contra! hneg
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, z r ≤ M :=
    ⟨∑ r, z r, fun r ↦ single_le_sum (fun r _ ↦ hz r) (mem_univ r)⟩
  set T := max (max M 1) (3 / -F z) with hTdef
  have hT : 0 < T := one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hTF : 2 / T < -F z := by
    have h1 : 3 / -F z ≤ T := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ hT]
    linarith
  set K : Set (R → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 T with hK
  have hmem : ∀ w, w ∈ K ↔ ∀ r, 0 ≤ w r ∧ w r ≤ T := fun w ↦ by
    simp only [hK, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc]
  have hcont : ContinuousOn F K := by
    refine ContinuousOn.sub (ContinuousOn.log (continuous_count G m A).continuousOn fun w hw ↦
      (hpos A w fun r ↦ ((hmem w).mp hw r).1).ne') (continuousOn_finsetSum _ fun r _ ↦ ?_)
    exact ContinuousOn.log (continuous_root.comp (continuous_apply r)).continuousOn fun w hw ↦
      (root_pos ((hmem w).mp hw r).1).ne'
  have hzK : z ∈ K := (hmem z).mpr fun r ↦
    ⟨hz r, (hM r).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  obtain ⟨w, hwK, hw⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn ⟨z, hzK⟩ hcont
  have hw3 := (hmem w).mp hwK
  have hw0 : ∀ r, 0 ≤ w r := fun r ↦ (hw3 r).1
  have hFw : F w < 0 := (hw hzK).trans_lt hneg
  have hstep : ∀ i ∈ A, ∀ t, 0 ≤ t → t ≤ T → F w ≤ F (update w i t) := fun i _ t h1 h2 ↦
    hw ((hmem _).mpr fun r ↦ by
      by_cases hr : r = i
      · subst hr
        simpa using ⟨h1, h2⟩
      · simpa [hr] using hw3 r)
  have hFt : ∀ i ∈ A, ∀ t, F (update w i t) = Real.log (t * count G m w (A.erase i) +
      (count G m w A - w i * count G m w (A.erase i))) - Real.log (root t) -
        ∑ r ∈ A.erase i, Real.log (root (w r)) := fun i hi t ↦ by
    simp only [hF]
    rw [count_update hi, sum_apply_update hi t fun s ↦ Real.log (root s)]
    ring
  have hlt : ∀ i ∈ A, w i < T := by
    intro i hi
    refine lt_of_le_of_ne (hw3 i).2 fun hiT ↦ ?_
    have h1 := ih _ (erase_ssubset hi) hw0
    have h2 := hpos (A.erase i) w hw0
    have h3 := Real.log_le_log (mul_pos (hiT ▸ hT) h2) (mul_count_le (G := G) hm hw0 hi)
    rw [Real.log_mul (hiT ▸ hT).ne' h2.ne', hiT] at h3
    have h4 := Real.log_le_log (root_pos hT.le) (root_le hT.le)
    have h5 := log_add_two_le hT
    have h6 : F w ≤ F z := hw hzK
    simp only [hF] at h6 hTF
    rw [← add_sum_erase _ _ hi, hiT] at h6
    linarith
  have hgt : ∀ i ∈ A, 0 < w i := by
    intro i hi
    refine lt_of_le_of_ne (hw0 i) fun hi0 ↦ ?_
    have hC := hpos (A.erase i) w hw0
    have hZ := hpos A w hw0
    obtain ⟨t, h1, h2, h3⟩ := exists_linear_lt_log_root (div_pos hC hZ) hT
    have h4 := hstep i hi t h1.le h2.le
    have h5 := hFt i hi (w i)
    rw [update_eq_self] at h5
    rw [h5, hFt i hi t, ← hi0, root_zero, Real.log_one] at h4
    simp only [zero_mul, sub_zero, zero_add] at h4
    have h6 : Real.log (t * count G m w (A.erase i) + count G m w A) - Real.log (count G m w A) ≤
        count G m w (A.erase i) / count G m w A * t := by
      rw [← Real.log_div (by positivity) hZ.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    linarith
  refine hFw.not_ge (sub_nonneg.mpr (h A hA w hw0 hgt fun i hi ↦ ?_))
  have hC := hpos (A.erase i) w hw0
  have hZ := hpos A w hw0
  have hwi := hgt i hi
  have hs : 0 < √(w i ^ 2 + 4 * w i) := Real.sqrt_pos.mpr (by positivity)
  have hd : HasDerivAt (fun t ↦ F (update w i t))
      (count G m w (A.erase i) / count G m w A - 1 / √(w i ^ 2 + 4 * w i)) (w i) := by
    simp only [hFt i hi]
    have h1 : HasDerivAt (fun t ↦ t * count G m w (A.erase i) +
        (count G m w A - w i * count G m w (A.erase i))) (1 * count G m w (A.erase i)) (w i) :=
      ((hasDerivAt_id' (w i)).mul_const _).add_const _
    refine ((HasDerivAt.sub (h1.log ?_) (hasDerivAt_log_root hwi)).sub_const _).congr_deriv ?_
    · rw [add_sub_cancel]
      exact hZ.ne'
    · rw [add_sub_cancel, one_mul]
  have hmin : IsLocalMin (fun t ↦ F (update w i t)) (w i) := by
    filter_upwards [Ioo_mem_nhds hwi (hlt i hi)] with t ht
    rw [update_eq_self]
    exact hstep i hi t ht.1.le ht.2.le
  have h1 := hmin.hasDerivAt_eq_zero hd
  rw [sub_eq_zero, div_eq_div_iff hZ.ne' hs.ne', one_mul] at h1
  rw [div_eq_iff hC.ne', mul_comm]
  exact h1.symm

end FreeLabel
