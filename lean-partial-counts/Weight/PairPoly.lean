import Weight.Loss
import Weight.PairClose

/-! # Finite-size correction to the loss polynomial

As in Weight.loss_poly, but use Neutral.third_coeff before the geometric
tail. The same factor f works from degree three onward. -/

open Finset NTCoeff Neutral
open scoped Classical
namespace Weight.Pair

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}

/-- The next deletion can be bounded in either order. -/
theorem coeff_min {M U : ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hw : 0 < W ∅) (hM : 0 ≤ M)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A) :
    2 * coeff s u W 2 ≤ M * joint s u
      (fun i j => min (max (W {i}/W ∅) U) (max (W {j}/W ∅) U)) * W ∅ := by
  let T i := max (W {i}/W ∅) U
  have aux (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s.erase i) :
      W (insert j {i}) ≤ M*T i * W ∅ := by
    have d := hd {i} (by simpa using hi) j (mem_of_mem_erase hj)
      (by simpa using ne_of_mem_erase hj)
    rw [mul_assoc]
    exact d.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mp (le_max_left _ _)) hM)
  rw [coeff_two, joint, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_of_mem_erase hj
  have b : W (insert j {i}) ≤ M * min (T i) (T j) * W ∅ := by
    rcases le_total (T i) (T j) with h | h
    · rw [min_eq_left h]; exact aux i hi j hj
    · rw [min_eq_right h, pair_comm j i]
      exact aux j hj' i (mem_erase.mpr ⟨(ne_of_mem_erase hj).symm, hi⟩)
  change _ ≤ M * (u i * u j * min (T i) (T j)) * W ∅
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (hu i hi) (hu j hj'))]

/-- Upper bound on the polynomial coefficient per quadratic term. -/
noncomputable def fee (r A0 P T M f : ℝ) : ℝ :=
  A0*r^2 - (1-r)^2 + r*P + f*((A0*r^3 + (1-r)^3)*(M/3) + T*(M^2/12) +
    (A0*r^5 + (1-r)^5)*(M^3/60/(1-M/6)))

/-- **Polynomial step with losses.** `D i` is the error of the bound that deletes row `i`, and `U` is a
lower bound for the quotients of long paths. -/
theorem loss_poly {r d d' H M P T U f : ℝ} {D : ι → ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hM : 0 ≤ M) (hM6 : M < 6) (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hd0' : 0 ≤ d') (hdr : d ≤ r)
    (hrel : d * (1/r + d') = r * d') (hD : ∀ i ∈ s, 0 ≤ D i) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (h4 : ((1-r) + d*H)*r^4 - (1-r)^4 ≤ T)
    (hs : 2 ≤ #s) (hMp : 0 < M) (hf : 0 ≤ f) (hfrac : (#s:ℝ)-2 ≤ f * #s)
    (main : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) ≤ P * coeff s u W 2 +
      ∑ i ∈ s, u i * (D i * W {i}) - ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0) :
    ((1-r) + d*H) * poly s u W r - poly s u W (-(1-r)) ≤
      -(1 - ((1-r) + d*H)) * (1 - ∑ i ∈ s, u i) * W ∅ + fee r ((1-r) + d*H) P T M f * coeff s u W 2 +
        r * ∑ i ∈ s, u i * (D i * W {i}) -
        (1 - ((1-r) + d*H)) * ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0 := by
  set a := 1-r with ha
  set σ := ∑ i ∈ s, u i with hσ
  set c := coeff s u W with hc
  set A0 := a + d*H with hA0
  have ha0 : 0 < a := by linarith
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ M * c j := contraction hu hm hw hM hd j
  have hdH : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have hdH0 : 0 ≤ d*H := mul_nonneg hd0 hH
  have hA2 : 0 ≤ 1 - A0 := by linarith
  have hA3 : 1 - A0 ≤ r := by linarith
  have e0 : c 0 = W ∅ := by simp [hc, coeff]
  have e1 : c 1 = ∑ i ∈ s, u i * W {i} := by simp [hc, coeff, powersetCard_one]
  have hDs : 0 ≤ ∑ i ∈ s, u i * (D i * W {i}) := sum_nonneg fun i hi =>
    mul_nonneg (hu i hi) (mul_nonneg (hD i hi) (hw _ (by simpa using hi)))
  have low : -(1-A0) * c 0 + (A0*r + a) * c 1 ≤
      -(1-A0) * (1-σ) * c 0 + r * (P * c 2) + r * ∑ i ∈ s, u i * (D i * W {i}) -
        (1-A0) * ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0 := by
    have h1 : A0*r + a ≤ (1-A0) * (1/r - r + d'*H) := by
      have : (1-A0) * (1/r - r + d'*H) - (A0*r + a) = d*d'*(H*(1-H)) := by
        have hrr : r * (1/r) = 1 := by field_simp
        simp only [hA0, ha]
        linear_combination (-H)*hrel + hrr
      have := mul_nonneg (mul_nonneg hd0 hd0') (mul_nonneg hH (sub_nonneg.mpr hH1))
      linarith
    have h3 : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) =
        (1/r - r + d'*H) * c 1 - σ * c 0 := by
      rw [e0, e1, hσ, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3] at main
    have h4 := mul_le_mul_of_nonneg_right h1 (hc0 1)
    have h5 := mul_le_mul_of_nonneg_left main hA2
    have h7 := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hP (hc0 2))
    have h8 := mul_le_mul_of_nonneg_right hA3 hDs
    linarith
  -- Rescale just the first three coefficients in the tail lemma.
  let c' (j : ℕ) := if j ≤ 2 then f * c j else c j
  have hc' (j : ℕ) : 0 ≤ c' j := by
    unfold c'
    split <;> first | exact mul_nonneg hf (hc0 j) | exact hc0 j
  have hcon' (j : ℕ) : ((j:ℝ)+1) * c' (j+1) ≤ M * c' j := by
    rcases lt_trichotomy j 2 with hj | rfl | hj
    · simp only [c', show j+1 ≤ 2 by omega, hj.le, ite_true]
      linarith only [mul_le_mul_of_nonneg_left (hcon j) hf]
    · have hpos : (0:ℝ) < #s := by exact_mod_cast (show 0 < #s by omega)
      have cap : (#s:ℝ) * (3 * c 3) ≤ ((#s:ℝ)-2)*(M*c 2) := third_coeff hMp hs hu hm hw hd
      norm_num [c']
      refine le_of_mul_le_mul_left (a := (#s:ℝ)) ?_ hpos
      linarith only [cap, mul_le_mul_of_nonneg_right hfrac (mul_nonneg hM (hc0 2))]
    · simp only [c', show ¬j+1 ≤ 2 by omega, not_le.mpr hj, ite_false]
      exact hcon j
  have ht := tail hr.le hr1.le ha0.le (by linarith) (show 0 ≤ A0 by linarith)
    hM hM6 hc' hcon' hT h4 #s
  have eq : ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c' j =
      ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c j := by
    refine sum_congr rfl fun j hj => ?_
    have h3 := (mem_Ico.mp hj).1
    rw [show c' j = c j by unfold c'; exact if_neg (by omega)]
  rw [eq, show c' 2 = f * c 2 from if_pos le_rfl] at ht
  have split : A0 * poly s u W r - poly s u W (-a) = (-(1-A0) * c 0 + (A0*r + a) * c 1) +
      (A0*r^2 - a^2) * c 2 + ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c j := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib,
      sum_congr rfl (g := fun j => (A0*r^j - (-a)^j) * c j) fun j _ => by simp only [hc]; ring,
      ← sum_range_add_sum_Ico _ (show 3 ≤ #s+3 by omega)]
    congr 1
    simp only [sum_range_succ, sum_range_zero]
    ring
  rw [e0] at low
  rw [split, fee, ← ha, e0]
  linarith

end Weight.Pair
