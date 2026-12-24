module

public import FreeLabel.Choices
public import FreeLabel.RingValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FreeLabel.Minimum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# One good row in every set of rows

Three lower bounds for the count. In each of them it is enough that every set of rows has one row
in which the free label is not too likely, for all masses of the free labels.
-/

@[expose] public section

namespace FreeLabel

open Finset
open scoped Classical

/-- The larger root `t` of `t + 1 / t = z + 2`. -/
noncomputable def root (z : ℝ) : ℝ := (z + 2 + √(z ^ 2 + 4 * z)) / 2

theorem root_add_inv {z : ℝ} (hz : 0 ≤ z) : root z + 1 / root z = z + 2 := by
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + 4 * z)
  have h2 : 0 < z + 2 + √(z ^ 2 + 4 * z) := by positivity
  rw [root]
  generalize √(z ^ 2 + 4 * z) = s at h1 h2
  field_simp
  linarith

theorem root_pos {z : ℝ} (hz : 0 ≤ z) : 0 < root z := by
  unfold root
  positivity

theorem root_le {z : ℝ} (hz : 0 ≤ z) : root z ≤ z + 2 := by
  have : √(z ^ 2 + 4 * z) ≤ z + 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold root
  linarith

theorem continuous_root : Continuous root := by
  unfold root
  fun_prop

theorem hasDerivAt_log_root {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ Real.log (root t)) (1 / √(z ^ 2 + 4 * z)) z := by
  have h0 : 0 < z ^ 2 + 4 * z := by positivity
  have hs := Real.sqrt_pos.mpr h0
  have h1 : HasDerivAt (fun t ↦ t ^ 2 + 4 * t) (2 * z + 4) z :=
    (((hasDerivAt_pow 2 z).add ((hasDerivAt_id' z).const_mul 4))).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t ↦ t + 2 + √(t ^ 2 + 4 * t))
      (1 + (2 * z + 4) / (2 * √(z ^ 2 + 4 * z))) z :=
    ((hasDerivAt_id' z).add_const 2).add (h1.sqrt h0.ne')
  refine ((h2.div_const 2).log (root_pos hz.le).ne').congr_deriv ?_
  have h3 : z + 2 + √(z ^ 2 + 4 * z) ≠ 0 := by positivity
  generalize √(z ^ 2 + 4 * z) = s at hs h3
  field_simp
  ring

theorem root_zero : root 0 = 1 := by norm_num [root]

theorem add_one_le_root {z : ℝ} (hz : 0 ≤ z) : z + 1 ≤ root z := by
  have : z ≤ √(z ^ 2 + 4 * z) := Real.le_sqrt_of_sq_le (by linarith)
  unfold root
  linarith

theorem ringValue_eq_root {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ringValue n z = root z ^ n + (1 / root z) ^ n := by
  rw [one_div, ← ringValue_eq_pow (root_pos hz).ne', ← one_div, root_add_inv hz, add_sub_cancel_right]

theorem pathValue_mul {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    pathValue (t + 1 / t) n * (t - 1 / t) = t ^ n - (1 / t) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathValue]
  | one => simp [pathValue]
  | more n h1 h2 =>
    rw [pathValue, sub_mul, mul_assoc, h2, h1]
    linear_combination (t ^ n - (1 / t) ^ n) * mul_one_div_cancel ht

theorem ratio_eq_root {z : ℝ} (hz : 0 < z) (n : ℕ) : ratio (z + 2) n =
    (root z ^ n - (1 / root z) ^ n) / (root z ^ (n + 1) - (1 / root z) ^ (n + 1)) := by
  have h0 := root_pos hz.le
  have h1 : 1 / root z < root z := by
    have h2 := add_one_le_root hz.le
    rw [div_lt_iff₀ h0]
    nlinarith
  rw [← pathValue_mul h0.ne', ← pathValue_mul h0.ne', root_add_inv hz.le,
    mul_div_mul_right _ _ (sub_pos.mpr h1).ne', ratio_eq (by linarith)]

theorem continuous_ringValue (n : ℕ) : Continuous (ringValue n) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_ringValue n z).continuousAt

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)}
  {m : (Σ r, L r) → ℝ} {z : R → ℝ}

/-- All free masses are at least some `c > 0`. -/
theorem exists_pos_le (hz : ∀ r, 0 < z r) : ∃ c, 0 < c ∧ ∀ r, c ≤ z r := by
  cases isEmpty_or_nonempty R
  · exact ⟨1, one_pos, fun r ↦ isEmptyElim r⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min z
    exact ⟨z i, hz i, hi⟩

/-- **Comparison with an infinite path.** -/
theorem prod_root_le_count (hm : ∀ v, 0 ≤ m v)
    (good : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, 0 < z r) → ∃ i ∈ A,
      count G m z (A.erase i) / count G m z A ≤ 1 / √(z i ^ 2 + 4 * z i))
    (hz : ∀ r, 0 < z r) : ∏ r, root (z r) ≤ count G m z univ := by
  obtain ⟨c, hc, hcz⟩ := exists_pos_le hz
  have h := sum_le_log_count (G := G) (m := m) hc (φ := fun t ↦ Real.log (root t))
    (φ' := fun t ↦ 1 / √(t ^ 2 + 4 * t)) (fun t ht ↦ hasDerivAt_log_root (hc.trans_le ht))
    (fun t ht ↦ Real.log_le_log (root_pos (hc.le.trans ht)) (root_le (hc.le.trans ht))) hm
    (fun A hA w hw ↦ good A hA w fun r ↦ hc.trans_le (hw r)) univ hcz
  have hpos : ∀ r, 0 < root (z r) := fun r ↦ root_pos (hz r).le
  rwa [← Real.log_prod fun r _ ↦ (hpos r).ne', Real.log_le_log_iff
    (prod_pos fun r _ ↦ hpos r) (count_pos hm hz _)] at h

/-- The same bound from an inequality for the sum over the rows. -/
theorem prod_root_le_count_of_sum (hm : ∀ v, 0 ≤ m v)
    (h : ∀ A : Finset R, ∀ z : R → ℝ, (∀ r, 0 < z r) →
      0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
        (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)))
    (hz : ∀ r, 0 < z r) : ∏ r, root (z r) ≤ count G m z univ := by
  refine prod_root_le_count hm (fun A hA w hw ↦ ?_) hz
  obtain ⟨i, hi, h1⟩ := exists_le_of_sum_le (f := fun _ ↦ (0 : ℝ)) hA
    (sum_const_zero.trans_le (h A w hw))
  have hC := count_pos (G := G) hm hw (A.erase i)
  have hZ := count_pos (G := G) hm hw A
  have hwi := hw i
  refine ⟨i, hi, ?_⟩
  rw [← one_div_div]
  refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have h2 := div_pos hZ hC
  rw [← inv_div (count G m w A)] at h1
  generalize count G m w A / count G m w (A.erase i) = g at h1 h2
  have h3 := mul_nonneg h1 h2.le
  rw [sub_mul, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one] at h3
  linarith

/-- **Comparison with the ring with `n + 1` rows**, for free masses at least `c`. -/
theorem prod_ringValue_le_count {n : ℕ} {c : ℝ} (hc : 0 < c) (hm : ∀ v, 0 ≤ m v)
    (good : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, c ≤ z r) → ∃ i ∈ A,
      count G m z (A.erase i) / count G m z A ≤ 1 / (z i + 2 - 2 * ratio (z i + 2) n))
    (hz : ∀ r, c ≤ z r) :
    ∏ r, ringValue (n + 1) (z r) ^ (1 / (n + 1 : ℕ) : ℝ) ≤ count G m z univ := by
  have hR : ∀ t : ℝ, c ≤ t → 0 < ringValue (n + 1) t := fun t ht ↦
    ringValue_pos (hc.trans_le ht) _
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have key := sum_le_log_count (G := G) (m := m) (c := c)
    (φ := fun t ↦ 1 / (n + 1 : ℕ) * Real.log (ringValue (n + 1) t))
    (φ' := fun t ↦ 1 / (t + 2 - 2 * ratio (t + 2) n)) hc (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) hm good univ hz
  · rw [← Real.log_le_log_iff (prod_pos fun r _ ↦ Real.rpow_pos_of_pos (hR _ (hz r)) _)
      (count_pos hm (fun r ↦ hc.trans_le (hz r)) _),
      Real.log_prod fun r _ ↦ (Real.rpow_pos_of_pos (hR _ (hz r)) _).ne',
      sum_congr rfl fun r _ ↦ Real.log_rpow (hR _ (hz r)) _]
    exact key
  · refine (((hasDerivAt_ringValue (n + 1) t).log (hR t ht).ne').const_mul _).congr_deriv ?_
    rw [deriv_div_ringValue (hc.le.trans ht)]
    field_simp
  · rw [one_div, inv_mul_le_iff₀ hN, ← Real.log_pow]
    exact Real.log_le_log (hR t ht) (ringValue_le_pow (hc.le.trans ht) n)

/-- **The sharp form without a number of rows.** -/
theorem prod_root_add_inv_le_count [Nonempty R] (hm : ∀ v, 0 ≤ m v)
    (good : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, 0 < z r) → ∃ i ∈ A,
      (z i ^ 2 + 4 * z i) * count G m z (A.erase i) ^ 2 + 4 ≤ count G m z A ^ 2)
    (hz : ∀ r, 0 < z r) :
    ∏ r, root (z r) + 1 / ∏ r, root (z r) ≤ count G m z univ := by
  have hpos : ∀ A : Finset R, ∀ z : R → ℝ, (∀ r, 0 < z r) → 0 < count G m z A := fun A z hz ↦
    count_pos hm hz A
  have htwo : ∀ A : Finset R, A.Nonempty → ∀ z : R → ℝ, (∀ r, 0 < z r) →
      2 < count G m z A := by
    intro A hA z hz
    obtain ⟨i, -, hi⟩ := good A hA z hz
    have h1 := hz i
    have h2 := hpos (A.erase i) z hz
    have h3 : 0 < (z i ^ 2 + 4 * z i) * count G m z (A.erase i) ^ 2 := by positivity
    nlinarith [hpos A z hz]
  obtain ⟨c, hc, hcz⟩ := exists_pos_le hz
  have key := sum_le_of_good_row (G := G) (m := m) (φ := fun t ↦ Real.log (root t))
    (φ' := fun t ↦ 1 / √(t ^ 2 + 4 * t)) (Ψ := fun x ↦ Real.log (root (x - 2)))
    (Ψ' := fun x ↦ 1 / √((x - 2) ^ 2 + 4 * (x - 2))) (κ := 6) hc
    (fun t ht ↦ hasDerivAt_log_root (hc.trans_le ht)) (fun A hA w hw ↦ ?_) (fun A hA w hw ↦ ?_)
    (fun A i hi w hw h2 ↦ ?_) (fun A hA w hw ↦ ?_) univ_nonempty hcz
  · have hZ := htwo univ univ_nonempty z hz
    have hr : ∀ r, 0 < root (z r) := fun r ↦ root_pos (hz r).le
    have hP : 1 ≤ ∏ r, root (z r) := by
      rw [← prod_const_one (s := (univ : Finset R))]
      exact prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun r _ ↦ by
        linarith [add_one_le_root (hz r).le, hz r]
    have hE : 0 < root (count G m z univ - 2) := root_pos (by linarith)
    have hsum := root_add_inv (by linarith : 0 ≤ count G m z univ - 2)
    rw [← Real.log_prod fun r _ ↦ (hr r).ne', Real.log_le_log_iff (by linarith) hE] at key
    rw [show count G m z univ = root (count G m z univ - 2) + 1 / root (count G m z univ - 2) by
      linarith]
    generalize root (count G m z univ - 2) = E at key hE
    generalize ∏ r, root (z r) = P at key hP
    have hP0 : 0 < P := by linarith
    have h1 : 0 ≤ (E - P) * (E * P - 1) / (E * P) := by
      refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity)
      nlinarith
    have h2 : (E - P) * (E * P - 1) / (E * P) = E + 1 / E - (P + 1 / P) := by
      field_simp
      ring
    linarith
  · have := htwo A hA w fun r ↦ hc.trans_le (hw r)
    exact HasDerivAt.comp_sub_const (count G m w A) 2 (hasDerivAt_log_root (by linarith))
  · have := htwo A hA w fun r ↦ hc.trans_le (hw r)
    exact Real.log_le_log (root_pos (by linarith))
      ((root_le (by linarith)).trans_eq (sub_add_cancel _ _))
  · have hw0 : ∀ r, 0 < w r := fun r ↦ hc.trans_le (hw r)
    have hY1 : 1 ≤ count G m w (A.erase i) := by
      rcases (A.erase i).eq_empty_or_nonempty with he | he
      · rw [he, count_empty]
      · linarith [htwo _ he w hw0]
    have hZ := mul_count_le (G := G) hm (fun r ↦ (hw0 r).le) hi
    have hZ2 := htwo A ⟨i, hi⟩ w hw0
    generalize count G m w (A.erase i) = Y at hY1 hZ
    generalize count G m w A = Z at hZ hZ2
    generalize w i = t at h2 hZ
    have ht : 0 < t := by linarith
    have hY : 0 < Y := by linarith
    have htY : 2 ≤ t * Y := by nlinarith
    have h1 : Y * (t + 2) ≤ (t * Y - 1) * (6 / t + 1) := by
      have : 0 ≤ ((t * Y - 1) * (6 + t) - Y * (t + 2) * t) / t := by
        refine div_nonneg ?_ ht.le
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hY1)]
      have e : ((t * Y - 1) * (6 + t) - Y * (t + 2) * t) / t =
          (t * Y - 1) * (6 / t + 1) - Y * (t + 2) := by
        field_simp
      linarith
    calc Real.log Y + Real.log (root t) ≤ Real.log Y + Real.log (t + 2) := by
          gcongr
          exacts [root_pos ht.le, root_le ht.le]
      _ = Real.log (Y * (t + 2)) := (Real.log_mul hY.ne' (by positivity)).symm
      _ ≤ Real.log ((t * Y - 1) * (6 / t + 1)) := Real.log_le_log (by positivity) h1
      _ = Real.log (t * Y - 1) + Real.log (6 / t + 1) :=
          Real.log_mul (by linarith) (by positivity)
      _ ≤ Real.log (root (Z - 2)) + 6 / t := by
          refine add_le_add (Real.log_le_log (by linarith) ?_)
            ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_right _ _))
          linarith [add_one_le_root (by linarith : 0 ≤ Z - 2)]
  · obtain ⟨i, hi, h⟩ := good A hA w fun r ↦ hc.trans_le (hw r)
    refine ⟨i, hi, ?_⟩
    have hC := hpos (A.erase i) w fun r ↦ hc.trans_le (hw r)
    have hZ := htwo A hA w fun r ↦ hc.trans_le (hw r)
    have hwi := hc.trans_le (hw i)
    have hs : 0 < w i ^ 2 + 4 * w i := by positivity
    rw [one_div_mul_eq_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_pos.mpr hs), one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hs.le]
    linarith

end FreeLabel
