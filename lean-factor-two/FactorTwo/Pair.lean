module

public import FactorTwo.Link
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# A row and a group of two rows

The labels of three rows have probabilities `p a`, `q b`, `r c`, the numbers `f`, `g`, `h` in
`[0, 1]` are the strengths of the conflicts between the first and the second, the first and the
third, and the second and the third row, and every label has conflicts of mean at most `1 / 2` with
the other two rows together. For a label `a` of the first row let `Q a` be the mean over `b` and `c`
of the product of the three factors `1 - strength`. The geometric mean of `Q` is at least `1 / 4`
(`log_pair`).
-/

@[expose] public section

namespace FactorTwo

open Finset

/-- The last step: `(1 - t) log (2 + t) + t log ((1 + t) / 2) ≥ 0` on `[0, 1]`. -/
theorem last_step {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (1 - t) * Real.log (2 + t) + t * Real.log ((1 + t) / 2) := by
  have h2 : 1 / 2 ≤ Real.log (2 + t) := by
    have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 + t)
    linarith [Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))]
  have h3 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (1 + t) / 2)
  have h4 : t * ((1 - t) / (1 + t)) ≤ (1 - t) * (1 / 2) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 - t)]
  have h5 : 1 - ((1 + t) / 2)⁻¹ = -((1 - t) / (1 + t)) := by
    have : 1 + t ≠ 0 := by linarith
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left h3 h0]

/-- From the bound for a single label to the geometric mean. -/
theorem mean_log_nonneg {α : Type*} [Fintype α] {p s Z : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hs : ∀ a, 0 ≤ s a) (hs1 : ∀ a, s a ≤ 1) {t : ℝ}
    (ht : ∑ a, p a * s a = t) (hZ : ∀ a, (2 - s a) * (1 + (t - s a) / 2) ≤ Z a) :
    0 ≤ ∑ a, p a * Real.log (Z a) := by
  have ht0 : 0 ≤ t := ht ▸ sum_nonneg fun a _ ↦ mul_nonneg (hp a) (hs a)
  have ht1 : t ≤ 1 := by
    rw [← ht, ← hp1]
    exact sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hp a) (hs1 a)
  have h (a) : (1 - s a) * Real.log (2 + t) + s a * Real.log ((1 + t) / 2) ≤ Real.log (Z a) := by
    have hs0 := hs a
    have hs1 := hs1 a
    have hc := strictConcaveOn_log_Ioi.concaveOn
    have h1 := hc.2 (Set.mem_Ioi.mpr two_pos) (Set.mem_Ioi.mpr one_pos)
      (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 (s a))
    have h2 := hc.2 (Set.mem_Ioi.mpr (by linarith : 0 < (2 + t) / 2))
      (Set.mem_Ioi.mpr (by linarith : 0 < (1 + t) / 2))
      (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 (s a))
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at h1 h2
    rw [show (1 - s a) * 2 + s a = 2 - s a by ring] at h1
    rw [show (1 - s a) * ((2 + t) / 2) + s a * ((1 + t) / 2) = 1 + (t - s a) / 2 by ring] at h2
    have h3 : Real.log (2 + t) = Real.log 2 + Real.log ((2 + t) / 2) := by
      rw [← Real.log_mul two_ne_zero (by linarith), mul_div_cancel₀ _ two_ne_zero]
    have h4 := Real.log_le_log (mul_pos (by linarith) (by linarith)) (hZ a)
    rw [Real.log_mul (by linarith) (by linarith)] at h4
    rw [h3]
    linarith
  refine (last_step ht0 ht1).trans (le_trans (le_of_eq ?_)
    (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (hp a)))
  have h1 : ∑ a, p a * (1 - s a) = 1 - t := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hp1, ht]
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, h1, ht]

/-- The bound for a single label. `u` and `v` are the parts of the two rows in conflict with it, `e`
is the mean of the conflicts between the two rows after the choice of the label. -/
theorem single_label {u v e t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (h1 : e ≤ 2 - u) (h2 : e ≤ 2 - v) (h3 : e ≤ 2 - t) :
    (2 - (u + v)) * (1 + (t - (u + v)) / 2) ≤ (2 - u) * (2 - v) - e := by
  rcases le_total u v with h | h
  · rcases le_total t v with h' | h' <;>
      nlinarith [mul_nonneg hu hv, mul_nonneg hu (sub_nonneg.mpr h),
        mul_nonneg (add_nonneg hu hv) (sub_nonneg.mpr h'),
        mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h')]
  · rcases le_total t u with h' | h' <;>
      nlinarith [mul_nonneg hu hv, mul_nonneg hv (sub_nonneg.mpr h),
        mul_nonneg (add_nonneg hu hv) (sub_nonneg.mpr h'),
        mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h')]

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {p : α → ℝ} {q : β → ℝ} {r : γ → ℝ}
  {f : α → β → ℝ} {g : α → γ → ℝ} {h : β → γ → ℝ}

/-- The mean over the second and the third row, after the choice of `a` in the first. -/
noncomputable def pairMean (q : β → ℝ) (r : γ → ℝ) (f : α → β → ℝ) (g : α → γ → ℝ) (h : β → γ → ℝ)
    (a : α) : ℝ := ∑ b, q b * ∑ c, r c * ((1 - f a b) * (1 - g a c) * (1 - h b c))

/-- **A group of two rows.** -/
theorem log_pair (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (hr : ∀ c, 0 ≤ r c) (hp1 : ∑ a, p a = 1)
    (hq1 : ∑ b, q b = 1) (hr1 : ∑ c, r c = 1) (hf : ∀ a b, 0 ≤ f a b) (hf1 : ∀ a b, f a b ≤ 1)
    (hg : ∀ a c, 0 ≤ g a c) (hg1 : ∀ a c, g a c ≤ 1) (hh : ∀ b c, 0 ≤ h b c)
    (ha : ∀ a, ∑ b, q b * f a b + ∑ c, r c * g a c ≤ 1 / 2)
    (hb : ∀ b, ∑ a, p a * f a b + ∑ c, r c * h b c ≤ 1 / 2)
    (hc : ∀ c, ∑ a, p a * g a c + ∑ b, q b * h b c ≤ 1 / 2) :
    (∀ a, 0 < pairMean q r f g h a) ∧
      -(2 * Real.log 2) ≤ ∑ a, p a * Real.log (pairMean q r f g h a) := by
  set u : α → ℝ := fun a ↦ ∑ b, q b * f a b with hu
  set v : α → ℝ := fun a ↦ ∑ c, r c * g a c with hv
  set e : α → ℝ := fun a ↦ ∑ b, q b * ((1 - f a b) * ∑ c, r c * ((1 - g a c) * h b c)) with he
  set e' : ℝ := ∑ b, q b * ∑ c, r c * h b c with he'
  have hu0 (a) : 0 ≤ u a := sum_nonneg fun b _ ↦ mul_nonneg (hq b) (hf a b)
  have hv0 (a) : 0 ≤ v a := sum_nonneg fun c _ ↦ mul_nonneg (hr c) (hg a c)
  have hu1 (a) : ∑ b, q b * (1 - f a b) = 1 - u a := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hq1, hu]
  have hv1 (a) : ∑ c, r c * (1 - g a c) = 1 - v a := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hr1, hv]
  have hhb (b) : ∑ c, r c * h b c ≤ 1 / 2 := by
    linarith [hb b, sum_nonneg fun a (_ : a ∈ univ) ↦ mul_nonneg (hp a) (hf a b)]
  have hhc (c) : ∑ b, q b * h b c ≤ 1 / 2 := by
    linarith [hc c, sum_nonneg fun a (_ : a ∈ univ) ↦ mul_nonneg (hp a) (hg a c)]
  have hinner (a b) : ∑ c, r c * ((1 - g a c) * h b c) ≤ ∑ c, r c * h b c :=
    sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hh b c) (by linarith [hg a c])) (hr c)
  have hQ (a) : pairMean q r f g h a = (1 - u a) * (1 - v a) - e a := by
    rw [← hu1, ← hv1, he, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, ← mul_sub, ← mul_sub, ← sum_sub_distrib, mul_sum (a := 1 - f a b)]
    congr 1
    exact sum_congr rfl fun c _ ↦ by ring
  have he1 (a) : 4 * e a ≤ 2 - 2 * u a := by
    have : e a ≤ (∑ b, q b * (1 - f a b)) * (1 / 2) := by
      rw [sum_mul]
      refine sum_le_sum fun b _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hinner a b).trans (hhb b))
        (by linarith [hf1 a b])) (hq b)
    rw [hu1] at this
    linarith
  have he2 (a) : 4 * e a ≤ 2 - 2 * v a := by
    have h1 : e a ≤ ∑ c, r c * ((1 - g a c) * ∑ b, q b * h b c) := by
      have h2 : ∑ c, r c * ((1 - g a c) * ∑ b, q b * h b c) =
          ∑ b, q b * ∑ c, r c * ((1 - g a c) * h b c) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
      rw [h2]
      refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hq b)
      exact mul_le_of_le_one_left (sum_nonneg fun c _ ↦ mul_nonneg (hr c)
        (mul_nonneg (by linarith [hg1 a c]) (hh b c))) (by linarith [hf a b])
    have h2 : ∑ c, r c * ((1 - g a c) * ∑ b, q b * h b c) ≤
        (∑ c, r c * (1 - g a c)) * (1 / 2) := by
      rw [sum_mul]
      refine sum_le_sum fun c _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhc c)
        (by linarith [hg1 a c])) (hr c)
    rw [hv1] at h2
    linarith
  -- The mass of all conflicts.
  have hmass : 2 * e' + ∑ a, p a * (u a + v a) ≤ 1 := by
    have h1 : ∑ b, q b * (∑ a, p a * f a b + ∑ c, r c * h b c) ≤ 1 / 2 := by
      calc _ ≤ ∑ b, q b * (1 / 2) :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hb b) (hq b)
        _ = 1 / 2 := by rw [← sum_mul, hq1, one_mul]
    have h2 : ∑ c, r c * (∑ a, p a * g a c + ∑ b, q b * h b c) ≤ 1 / 2 := by
      calc _ ≤ ∑ c, r c * (1 / 2) :=
            sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hc c) (hr c)
        _ = 1 / 2 := by rw [← sum_mul, hr1, one_mul]
    have h3 : ∑ b, q b * ∑ a, p a * f a b = ∑ a, p a * u a := by
      simp only [hu, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    have h4 : ∑ c, r c * ∑ a, p a * g a c = ∑ a, p a * v a := by
      simp only [hv, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ by ring
    have h5 : ∑ c, r c * ∑ b, q b * h b c = e' := by
      simp only [he', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
    simp only [mul_add, sum_add_distrib, h3, h4, h5] at h1 h2 ⊢
    rw [← he'] at h1
    linarith
  have he3 (a) : e a ≤ e' := by
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (le_trans ?_ (hinner a b)) (hq b)
    exact mul_le_of_le_one_left (sum_nonneg fun c _ ↦ mul_nonneg (hr c)
      (mul_nonneg (by linarith [hg1 a c]) (hh b c))) (by linarith [hf a b])
  set t : ℝ := ∑ a, p a * (2 * u a + 2 * v a) with ht
  have ht' : t = 2 * ∑ a, p a * (u a + v a) := by
    rw [ht, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  have ht0 : 0 ≤ t :=
    sum_nonneg fun a _ ↦ mul_nonneg (hp a) (by linarith [hu0 a, hv0 a])
  have hs (a) : 2 * u a + 2 * v a ≤ 1 := by linarith [ha a]
  have hZ (a) : (2 - (2 * u a + 2 * v a)) * (1 + (t - (2 * u a + 2 * v a)) / 2) ≤
      4 * pairMean q r f g h a := by
    have h1 := single_label (e := 4 * e a) (t := t) (by linarith [hu0 a]) (by linarith [hv0 a])
      (hs a) (he1 a) (he2 a) (by linarith [he3 a])
    rw [hQ]
    linarith
  have hpos (a) : 0 < pairMean q r f g h a := by
    have h1 : 0 < (2 - (2 * u a + 2 * v a)) * (1 + (t - (2 * u a + 2 * v a)) / 2) :=
      mul_pos (by linarith [hs a]) (by linarith [hs a])
    linarith [hZ a]
  refine ⟨hpos, ?_⟩
  have h1 := mean_log_nonneg hp hp1 (fun a ↦ by linarith [hu0 a, hv0 a]) hs rfl hZ
  have h2 (a) : Real.log (4 * pairMean q r f g h a) =
      2 * Real.log 2 + Real.log (pairMean q r f g h a) := by
    rw [Real.log_mul four_ne_zero (hpos a).ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp only [h2, mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul] at h1
  linarith

end FactorTwo
