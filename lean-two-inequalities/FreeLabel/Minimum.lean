module

public import FreeLabel.Choices
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# One good row is enough

Suppose that for all free masses, and in every set `A` of rows, there is a row `i` in which the free
label has a probability of at most `z i * φ' (z i)`. Then the logarithm of the count is at least the
sum of the values `φ (z r)`.

The proof is an induction on the number of rows. Take the difference of the two sides, add the small
decreasing terms `1 / (T * z r)`, and take a minimum over the cube `c ≤ z r ≤ T`. If no `z r` is `T`
at the minimum, all partial derivatives are at least `0`, and there is no good row. So some `z r` is
`T`, and for large `T` this row can be removed at a small cost.
-/

@[expose] public section

namespace FreeLabel

open Finset Function Filter Topology
open scoped Classical

/-- The derivative at a minimum over an interval to the right. -/
theorem deriv_nonneg_of_le {f : ℝ → ℝ} {f' t T : ℝ} (hf : HasDerivAt f f' t) (htT : t < T)
    (hmin : ∀ s, t < s → s < T → f t ≤ f s) : 0 ≤ f' := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi t) (by simp)).mp hf.hasDerivWithinAt
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT htT] with s hs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin s hs.1 hs.2)) (by linarith [hs.1])

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z z' : R → ℝ} {A : Finset R}

theorem total_congr_free (h : ∀ r ∈ A, z r = z' r) (f : (∀ r, Option (L r)) → ℝ) :
    total G m z A f = total G m z' A f := by
  have h1 : factor (L := L) m z A = factor m z' A := by
    funext r o
    cases o with
    | none =>
      simp only [factor]
      split_ifs with hr
      exacts [h r hr, rfl]
    | some a => rfl
  rw [total, total, h1]

theorem continuous_count (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R) :
    Continuous fun z ↦ count G m z A := by
  simp only [count, total, mul_one]
  refine continuous_finsetSum _ fun x _ ↦ ?_
  split_ifs
  · refine continuous_finsetProd _ fun r _ ↦ ?_
    cases x r with
    | none =>
      simp only [factor]
      split_ifs
      exacts [continuous_apply r, continuous_const]
    | some a => exact continuous_const
  · exact continuous_const

/-- The count as a function of one free mass. -/
theorem count_update {i : R} (hi : i ∈ A) (t : ℝ) : count G m (Function.update z i t) A =
    t * count G m z (A.erase i) + (count G m z A - z i * count G m z (A.erase i)) := by
  have h1 : ∀ f, total G m (Function.update z i t) (A.erase i) f = total G m z (A.erase i) f :=
    total_congr_free fun r hr ↦ by simp [ne_of_mem_erase hr]
  have h2 := count_eq (G := G) (m := m) (z := Function.update z i t) hi
  simp only [blocked, count, h1, update_self] at h2
  rw [count_eq (z := z) hi]
  simp only [blocked, count, h2]
  ring

theorem mul_count_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) {i : R} (hi : i ∈ A) :
    z i * count G m z (A.erase i) ≤ count G m z A := by
  rw [count_eq hi]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ ↦
    mul_nonneg (hm _) (sub_nonneg.mpr (blocked_le hm hz _)))

theorem log_add_two_le {T : ℝ} (hT : 0 < T) : Real.log (T + 2) ≤ Real.log T + 2 / T := by
  rw [← sub_le_iff_le_add', ← Real.log_div (by linarith) hT.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The derivative in the direction `i` at a minimum. -/
theorem le_of_minimum {φ Ψ : ℝ → ℝ} {d e T : ℝ} {i : R} (hφ : HasDerivAt φ d (z i))
    (hΨ : HasDerivAt Ψ e (count G m z A)) (hi : i ∈ A) (hT : z i < T)
    (hmin : ∀ t, z i < t → t < T →
      Ψ (count G m z A) - φ (z i) ≤ Ψ (count G m (Function.update z i t) A) - φ t) :
    d ≤ e * count G m z (A.erase i) := by
  set C := count G m z (A.erase i)
  set H := count G m z A - z i * C with hH
  have hZ : count G m z A = z i * C + H := by rw [hH]; ring
  rw [hZ] at hΨ hmin
  have h1 : HasDerivAt (fun t ↦ t * C + H) (1 * C) (z i) :=
    ((hasDerivAt_id' (z i)).mul_const C).add_const H
  have h0 := deriv_nonneg_of_le ((HasDerivAt.comp (z i) hΨ h1).sub hφ) hT fun t h1 h2 ↦ by
    have h3 := hmin t h1 h2
    rwa [count_update hi, ← hH] at h3
  rw [one_mul] at h0
  linarith

omit [Fintype R] in
theorem sum_apply_update {i : R} (hi : i ∈ A) (t : ℝ) (f : ℝ → ℝ) :
    ∑ r ∈ A, f (Function.update z i t r) = f t + ∑ r ∈ A.erase i, f (z r) := by
  rw [← add_sum_erase _ _ hi, update_self]
  congr 1
  exact sum_congr rfl fun r hr ↦ by rw [update_of_ne (ne_of_mem_erase hr)]

private theorem lt_of_minimum {φ φ' Ψ : ℝ → ℝ} {c e T ε : ℝ} (hc : 0 < c)
    (hφ : ∀ t, c ≤ t → HasDerivAt φ (φ' t) t) (hΨ : HasDerivAt Ψ e (count G m z A))
    (hz : ∀ r, c ≤ z r) (hε : 0 < ε) {i : R} (hi : i ∈ A) (hT : z i < T)
    (hmin : ∀ t, z i < t → t < T →
      Ψ (count G m z A) - ∑ r ∈ A, φ (z r) + ε * ∑ r ∈ A, (z r)⁻¹ ≤
        Ψ (count G m (Function.update z i t) A) - ∑ r ∈ A, φ (Function.update z i t r) +
          ε * ∑ r ∈ A, (Function.update z i t r)⁻¹) :
    φ' (z i) < e * count G m z (A.erase i) := by
  have hzi := hc.trans_le (hz i)
  have h0 := le_of_minimum ((hφ _ (hz i)).sub ((hasDerivAt_inv hzi.ne').const_mul ε)) hΨ hi hT
    fun t h1 h2 ↦ by
      have h3 := hmin t h1 h2
      rw [sum_apply_update hi t φ, sum_apply_update hi t fun s ↦ s⁻¹, ← add_sum_erase _ _ hi,
        ← add_sum_erase _ (fun r ↦ (z r)⁻¹) hi] at h3
      simp only [Pi.sub_apply]
      linarith
  have h1 : 0 < ε * (z i ^ 2)⁻¹ := by positivity
  linarith

/-- **One good row is enough.** To bound a function `Ψ` of the count from below by a sum of
functions of the free masses, it is enough that in every set of rows one partial derivative has the
right sign. The assumption `hstep` compares `Ψ` with the count without row `i`, for large `z i`. -/
theorem sum_le_of_good_row {φ φ' Ψ Ψ' : ℝ → ℝ} {c κ : ℝ} (hc : 0 < c)
    (hφ : ∀ t, c ≤ t → HasDerivAt φ (φ' t) t)
    (hΨ : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, c ≤ z r) →
      HasDerivAt Ψ (Ψ' (count G m z A)) (count G m z A))
    (hlog : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, c ≤ z r) →
      Ψ (count G m z A) ≤ Real.log (count G m z A))
    (hstep : ∀ A : Finset R, ∀ i ∈ A, ∀ z : R → ℝ, (∀ r, c ≤ z r) → 2 ≤ z i →
      Real.log (count G m z (A.erase i)) + φ (z i) ≤ Ψ (count G m z A) + κ / z i)
    (good : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, c ≤ z r) →
      ∃ i ∈ A, Ψ' (count G m z A) * count G m z (A.erase i) ≤ φ' (z i))
    {A : Finset R} (hA : A.Nonempty) {z : R → ℝ} (hz : ∀ r, c ≤ z r) :
    ∑ r ∈ A, φ (z r) ≤ Ψ (count G m z A) := by
  induction A using Finset.strongInduction generalizing z with
  | H A ih =>
  set F : (R → ℝ) → ℝ := fun w ↦ Ψ (count G m w A) - ∑ r ∈ A, φ (w r) with hF
  suffices h : 0 ≤ F z by simpa [hF] using h
  have hinv : ∀ w : R → ℝ, (∀ r, c ≤ w r) → 0 ≤ ∑ r ∈ A, (w r)⁻¹ := fun w hw ↦
    sum_nonneg fun r _ ↦ inv_nonneg.mpr (hc.le.trans (hw r))
  have key : ∀ T, (∀ r, z r ≤ T) → 2 ≤ T → -(κ + ∑ r ∈ A, (z r)⁻¹) / T ≤ F z := by
    intro T hzT hT2
    have hT : 0 < T := by linarith
    set K : Set (R → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc c T with hK
    have hmem : ∀ w, w ∈ K ↔ ∀ r, c ≤ w r ∧ w r ≤ T := fun w ↦ by
      simp only [hK, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc]
    have hcont : ContinuousOn (fun w ↦ F w + 1 / T * ∑ r ∈ A, (w r)⁻¹) K := by
      have hcoord : ∀ r, ContinuousOn (fun w : R → ℝ ↦ w r) K := fun r ↦
        (continuous_apply r).continuousOn
      refine ContinuousOn.add (ContinuousOn.sub (fun w hw ↦ ?_) ?_) (continuousOn_const.mul ?_)
      · exact (ContinuousAt.comp (f := fun w ↦ count G m w A)
          (hΨ A hA w fun r ↦ ((hmem w).mp hw r).1).continuousAt
            (continuous_count G m A).continuousAt).continuousWithinAt
      · exact continuousOn_finsetSum _ fun r _ ↦ ContinuousOn.comp (t := Set.Ici c)
          (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt) (hcoord r)
            fun w hw ↦ ((hmem w).mp hw r).1
      · exact continuousOn_finsetSum _ fun r _ ↦ (hcoord r).inv₀ fun w hw ↦
          (hc.trans_le ((hmem w).mp hw r).1).ne'
    obtain ⟨w, hwK, hw⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
      ⟨z, (hmem z).mpr fun r ↦ ⟨hz r, hzT r⟩⟩ hcont
    have hw3 := (hmem w).mp hwK
    have hw1 : ∀ r, c ≤ w r := fun r ↦ (hw3 r).1
    obtain ⟨i, hi, hiT⟩ : ∃ i ∈ A, w i = T := by
      by_contra! hne
      obtain ⟨i, hi, hgood⟩ := good A hA w hw1
      refine hgood.not_gt (lt_of_minimum hc hφ (hΨ A hA w hw1) hw1 (one_div_pos.mpr hT) hi
        (lt_of_le_of_ne (hw3 i).2 (hne i hi)) fun t h2 h3 ↦ hw ((hmem _).mpr fun r ↦ ?_))
      by_cases hr : r = i
      · subst hr
        simpa using ⟨(hw3 r).1.trans h2.le, h3.le⟩
      · simpa [hr] using hw3 r
    have h1 : F w + 1 / T * ∑ r ∈ A, (w r)⁻¹ ≤ F z + 1 / T * ∑ r ∈ A, (z r)⁻¹ :=
      hw ((hmem z).mpr fun r ↦ ⟨hz r, hzT r⟩)
    have h2 := mul_nonneg (one_div_pos.mpr hT).le (hinv w hw1)
    have h3 : -κ / T ≤ F w := by
      have h4 : ∑ r ∈ A.erase i, φ (w r) ≤ Real.log (count G m w (A.erase i)) := by
        rcases (A.erase i).eq_empty_or_nonempty with he | he
        · simp [he, count_empty]
        · exact (ih _ (erase_ssubset hi) he hw1).trans (hlog _ he w hw1)
      have h5 := hstep A i hi w hw1 (hiT ▸ hT2)
      simp only [hF]
      rw [hiT] at h5
      rw [← add_sum_erase _ _ hi, hiT, neg_div]
      linarith
    rw [neg_add, add_div, neg_div T (∑ r ∈ A, _)]
    have h4 : (∑ r ∈ A, (z r)⁻¹) / T = 1 / T * ∑ r ∈ A, (z r)⁻¹ := by ring
    linarith
  by_contra! hneg
  set C := κ + ∑ r ∈ A, (z r)⁻¹ with hC
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, z r ≤ M :=
    ⟨∑ r, z r, fun r ↦ single_le_sum (fun r _ ↦ hc.le.trans (hz r)) (mem_univ r)⟩
  set T := max (max M 2) ((C + 1) / -F z)
  have hT : 2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have h1 := key T (fun r ↦ (hM r).trans ((le_max_left _ _).trans (le_max_left _ _))) hT
  have h2 : (C + 1) / -F z ≤ T := le_max_right _ _
  rw [div_le_iff₀ (by linarith)] at h2
  rw [div_le_iff₀ (by linarith)] at h1
  linarith

/-- If there is always a good row, the count is large. -/
theorem sum_le_log_count {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hφ : ∀ t, c ≤ t → HasDerivAt φ (φ' t) t) (hle : ∀ t, c ≤ t → φ t ≤ Real.log (t + 2))
    (hm : ∀ v, 0 ≤ m v) (good : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, c ≤ z r) →
      ∃ i ∈ A, count G m z (A.erase i) / count G m z A ≤ φ' (z i))
    (A : Finset R) {z : R → ℝ} (hz : ∀ r, c ≤ z r) :
    ∑ r ∈ A, φ (z r) ≤ Real.log (count G m z A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [count_empty]
  have hpos : ∀ A : Finset R, ∀ z : R → ℝ, (∀ r, c ≤ z r) → 0 < count G m z A := fun A z hz ↦
    count_pos hm (fun r ↦ hc.trans_le (hz r)) A
  refine sum_le_of_good_row (Ψ := Real.log) (Ψ' := fun t ↦ t⁻¹) (κ := 2) hc hφ
    (fun A _ z hz ↦ Real.hasDerivAt_log (hpos A z hz).ne') (fun A _ z _ ↦ le_rfl)
    (fun A i hi z hz _ ↦ ?_) (fun A hA z hz ↦ ?_) hA hz
  · have hzi := hc.trans_le (hz i)
    have h5 := hpos (A.erase i) z hz
    have h6 := Real.log_le_log (mul_pos hzi h5)
      (mul_count_le hm (fun r ↦ hc.le.trans (hz r)) hi)
    rw [Real.log_mul hzi.ne' h5.ne'] at h6
    linarith [(hle _ (hz i)).trans (log_add_two_le hzi)]
  · obtain ⟨i, hi, h⟩ := good A hA z hz
    exact ⟨i, hi, by rwa [inv_mul_eq_div]⟩

/-- If the lower bound is attained, every row is at least as good as in the bound. -/
theorem le_of_log_count_eq {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hφ : ∀ t, c ≤ t → HasDerivAt φ (φ' t) t) (hm : ∀ v, 0 ≤ m v)
    (hle : ∀ w : R → ℝ, (∀ r, c ≤ w r) → ∑ r ∈ A, φ (w r) ≤ Real.log (count G m w A))
    (hz : ∀ r, c ≤ z r) (heq : Real.log (count G m z A) = ∑ r ∈ A, φ (z r)) {i : R} (hi : i ∈ A) :
    φ' (z i) ≤ count G m z (A.erase i) / count G m z A := by
  have hZ := count_pos (G := G) hm (fun r ↦ hc.trans_le (hz r)) A
  rw [← inv_mul_eq_div]
  refine le_of_minimum (hφ _ (hz i)) (Real.hasDerivAt_log hZ.ne') hi (lt_add_one (z i))
    fun t h1 _ ↦ ?_
  have h2 := hle (Function.update z i t) fun r ↦ by
    by_cases hr : r = i
    · subst hr
      simpa using (hz r).trans h1.le
    · simpa [hr] using hz r
  rw [sum_apply_update hi] at h2
  rw [heq, ← add_sum_erase _ _ hi]
  linarith

/-- A continuous lower bound for all positive free masses also holds for free masses `0`. -/
theorem le_count_of_pos {f : (R → ℝ) → ℝ} (hf : Continuous f)
    (h : ∀ z : R → ℝ, (∀ r, 0 < z r) → f z ≤ count G m z univ) (hz : ∀ r, 0 ≤ z r) :
    f z ≤ count G m z univ := by
  have hc : Continuous fun ε : ℝ ↦ fun r ↦ z r + ε := by fun_prop
  have h1 : Tendsto (fun ε : ℝ ↦ f fun r ↦ z r + ε) (𝓝[>] 0) (𝓝 (f z)) := by
    simpa [Function.comp_def] using ((hf.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ count G m (fun r ↦ z r + ε) univ) (𝓝[>] 0)
      (𝓝 (count G m z univ)) := by
    simpa [Function.comp_def] using
      (((continuous_count G m univ).comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h _ fun r ↦ add_pos_of_nonneg_of_pos (hz r) hε

end FreeLabel
