import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NTUpper
noncomputable section
open Set Real

def num (q r : ℝ) := q + 2*q*r + r*r
def den (q r : ℝ) := q + (2*q-1)*r
def gap (q r : ℝ) := q * (log (num q r) - log (den q r)) - log (1+r)
def limitGap (r : ℝ) := r*(1+r)/(1+2*r) - log (1+r)

theorem parts {q r : ℝ} (hq : 1 < q) (hr : 0 ≤ r) :
    0 < num q r ∧ 0 < den q r := by
  have h : 0 < 2*q-1 := by linarith
  unfold num den
  constructor <;> positivity

theorem finite_derivative {q r : ℝ} (hq : 1 < q) (hr : 0 ≤ r) :
    HasDerivAt (gap q)
      (((q-1)*r / (num q r * den q r * (1+r))) * ((2*q-1)*r^2-q)) r := by
  obtain ⟨hn, hd⟩ := parts hq hr
  have i := hasDerivAt_id' r
  have n : HasDerivAt (num q) (2*q*1 + (1*r+r*1)) r :=
    (((i.const_mul (2*q)).const_add q).add (i.mul i))
  have d : HasDerivAt (den q) ((2*q-1)*1) r :=
    (i.const_mul (2*q-1)).const_add q
  have hv : 0 < 1+r := by positivity
  convert (((n.log hn.ne').sub (d.log hd.ne')).const_mul q).sub
    ((i.const_add 1).log hv.ne') using 1
  · rfl
  field_simp
  unfold num den
  ring

theorem infinite_derivative {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt limitGap ((r / ((1+2*r)^2 * (1+r))) * (2*r^2-1)) r := by
  have i := hasDerivAt_id' r
  have hv : 0 < 1+r := by positivity
  have hd : 0 < 1+2*r := by positivity
  convert ((i.mul (i.const_add 1)).fun_div ((i.const_mul 2).const_add 1) hd.ne').sub
    ((i.const_add 1).log hv.ne') using 1
  · rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- A positive crossing, with the exact sign on each side. -/
def Crossing (f : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ f s = 0 ∧ (∀ r, 0 < r → r < s → f r < 0) ∧ (∀ r, s < r → 0 < f r)

theorem crossing {f : ℝ → ℝ} {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : f 0 = 0) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ r, 0 < r → ∃ w : ℝ, 0 < w ∧ deriv f r = w * (a*r^2-b))
    (hR : 0 < R) (hpos : 0 < f R) : ∃ s, Crossing f s := by
  let c := √(b/a)
  have cp : 0 < c := Real.sqrt_pos.2 (div_pos hb ha)
  have cs : a*c^2 = b := by
    rw [show c^2 = b/a from Real.sq_sqrt (div_pos hb ha).le]
    field_simp
  have fall : StrictAntiOn f (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 c) (hc.mono Icc_subset_Ici_self)
    rw [interior_Icc]
    intro x hx
    obtain ⟨w, hw, he⟩ := hd x hx.1
    rw [he]
    exact mul_neg_of_pos_of_neg hw (sub_neg.mpr
      ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : 2 ≠ 0)) ha).trans_eq cs))
  have rise : StrictMonoOn f (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici c) (hc.mono (Ici_subset_Ici.mpr cp.le))
    rw [interior_Ici]
    intro x hx
    have h : c < x := hx
    obtain ⟨w, hw, he⟩ := hd x (cp.trans h)
    rw [he]
    exact mul_pos hw (sub_pos.mpr
      (cs.symm.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h cp.le (by decide : 2 ≠ 0)) ha)))
  have neg : ∀ x, 0 < x → x ≤ c → f x < 0 := fun x hx h =>
    (fall ⟨le_rfl, cp.le⟩ ⟨hx.le, h⟩ hx).trans_eq hz
  have cr : c ≤ R := le_of_not_gt fun h => (neg R hR h.le).not_gt hpos
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo cr
    (hc.mono fun _ hx => cp.le.trans hx.1) (show (0 : ℝ) ∈ Ioo (f c) (f R) from
      ⟨neg c cp le_rfl, hpos⟩)
  refine ⟨s, cp.trans hs.1, he, ?_, ?_⟩
  · intro r hr hrs
    rcases le_total r c with h | h
    · exact neg r hr h
    exact (rise h hs.1.le hrs).trans_eq he
  · intro r hr
    exact he.symm.trans_lt (rise hs.1.le (hs.1.trans hr).le hr)

def ratio (q r : ℝ) : ℝ :=
  (1 + r * (r/(1+2*r)) / q) / (1 - (r/(1+2*r)) / q)

theorem ratio_eq {q r : ℝ} (hq : 1 < q) (hr : 0 ≤ r) :
    ratio q r = num q r / den q r := by
  have hp : 0 < q := by linarith
  have h : 0 < 1+2*r := by positivity
  have hd := (parts hq hr).2
  have ht : 0 < 1 - r/(1+2*r)/q := by
    rw [sub_pos, div_lt_iff₀ hp, div_lt_iff₀ h]
    nlinarith
  unfold ratio
  rw [div_eq_div_iff ht.ne' hd.ne']
  field_simp
  unfold num den
  ring

theorem log_gap {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    gap q r = log (ratio q r ^ q) - log (1+r) := by
  have h : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨hn, hd⟩ := parts h hr
  rw [ratio_eq h hr, Real.log_pow, Real.log_div hn.ne' hd.ne']
  rfl

theorem large {q : ℕ} (hq : 2 ≤ q) : 0 < gap q (8*(q : ℝ)^2) := by
  have h : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hp : 0 < (q : ℝ) := by linarith
  let R : ℝ := 8*(q : ℝ)^2
  have hr : 0 < R := by unfold R; positivity
  have ht : 4*(q : ℝ) < ratio q R := by
    rw [ratio_eq h hr.le, lt_div_iff₀ (parts h hr.le).2]
    unfold num den R
    have hh : 0 < 48*(q : ℝ)-4 := by linarith
    linarith [mul_pos (pow_pos hp 2) hh]
  have hx : 1 < ratio q R := by linarith
  have hy : 1+R < ratio q R ^ q := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hx.le hq)
    apply lt_trans _ (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0))
    unfold R
    nlinarith
  rw [log_gap hq hr.le, sub_pos]
  exact Real.log_lt_log (by positivity) hy

theorem finite_crossing {q : ℕ} (hq : 2 ≤ q) : ∃ s, Crossing (gap q) s := by
  have h : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hp : 0 < (q : ℝ) := by linarith
  apply crossing (show 0 < 2*(q : ℝ)-1 by linarith) hp _ _ _ _ (large hq)
  · simp [gap, num, den]
  · exact fun x hx => (finite_derivative h hx).continuousAt.continuousWithinAt
  · intro r hr
    obtain ⟨hn, hd⟩ := parts h hr.le
    have hm := sub_pos.mpr h
    exact ⟨_, by positivity, (finite_derivative h hr.le).deriv⟩
  · positivity

theorem infinite_crossing : ∃ s, Crossing limitGap s := by
  have hpos : 0 < limitGap 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold limitGap
    rw [show (1 : ℝ)+15 = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith
  apply crossing (show (0 : ℝ) < 2 by norm_num) zero_lt_one _ _ _ _ hpos
  · simp [limitGap]
  · exact fun x hx => (infinite_derivative hx).continuousAt.continuousWithinAt
  · intro r hr
    exact ⟨_, by positivity, (infinite_derivative hr.le).deriv⟩
  · norm_num

theorem Crossing.compare {f : ℝ → ℝ} {s r : ℝ} (hs : Crossing f s) (hr : 0 < r) :
    (f r = 0 ↔ r = s) ∧ (f r ≤ 0 ↔ r ≤ s) := by
  obtain ⟨_, hz, hn, hp⟩ := hs
  rcases lt_trichotomy r s with h | h | h
  · simp [(hn r hr h).ne, h.ne, (hn r hr h).le, h.le]
  · simp [h, hz]
  · simp [(hp r h).ne', h.ne', (hp r h).not_ge, h.not_ge]

/-- Equation (1), including exactly which side is admissible. -/
theorem finite_threshold {q : ℕ} (hq : 2 ≤ q) :
    ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r →
      (ratio q r ^ q = 1+r ↔ r = s) ∧ (ratio q r ^ q ≤ 1+r ↔ r ≤ s) := by
  obtain ⟨s, hs⟩ := finite_crossing hq
  refine ⟨s, hs.1, fun r hr => ?_⟩
  have h : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨hn, hd⟩ := parts h hr.le
  have hp : 0 < ratio q r ^ q := by rw [ratio_eq h hr.le]; positivity
  have hv : 0 < 1+r := by positivity
  have hc := hs.compare hr
  rw [log_gap hq hr.le, sub_eq_zero, sub_nonpos, Real.log_le_log_iff hp hv] at hc
  exact ⟨(show ratio q r ^ q = 1+r ↔ log (ratio q r ^ q) = log (1+r) from
    ⟨congrArg log, fun e => Real.log_injOn_pos hp hv e⟩).trans hc.1, hc.2⟩

theorem infinite_threshold :
    ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r →
      (r*(1+r)/(1+2*r) = log (1+r) ↔ r = s) ∧
      (r*(1+r)/(1+2*r) ≤ log (1+r) ↔ r ≤ s) := by
  obtain ⟨s, hs⟩ := infinite_crossing
  refine ⟨s, hs.1, fun r hr => ?_⟩
  simpa only [limitGap, sub_eq_zero, sub_nonpos] using hs.compare hr

theorem finite_unique {q : ℕ} (hq : 2 ≤ q) :
    ∃! r : ℝ, 0 < r ∧ ratio q r ^ q = 1+r := by
  obtain ⟨s, hs, h⟩ := finite_threshold hq
  exact ⟨s, ⟨hs, (h s hs).1.mpr rfl⟩, fun r hr => (h r hr.1).1.mp hr.2⟩

theorem infinite_unique :
    ∃! r : ℝ, 0 < r ∧ r*(1+r)/(1+2*r) = log (1+r) := by
  obtain ⟨s, hs, h⟩ := infinite_threshold
  exact ⟨s, ⟨hs, (h s hs).1.mpr rfl⟩, fun r hr => (h r hr.1).1.mp hr.2⟩

theorem activity_strict : StrictMonoOn (fun r : ℝ => r*(1+r)) (Ici 0) := by
  intro r hr s _ h
  change 0 ≤ r at hr
  dsimp
  nlinarith

theorem cap_one {r : ℝ} (hr : 0 ≤ r) : ratio 1 r = 1+r := by
  have hd : 0 < 1+2*r := by positivity
  have hp : 0 < 1-r/(1+2*r) := by rw [sub_pos, div_lt_iff₀ hd]; linarith
  unfold ratio
  rw [div_one, div_one, div_eq_iff hp.ne']
  field_simp
  ring

theorem cap_two :
    ratio 2 ((1+√5)/2) ^ 2 = 1+(1+√5)/2 ∧
    ((1+√5)/2)*(1+(1+√5)/2) = 2+√5 := by
  have h : (√5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : 0 < (1+√5)/2 := by positivity
  have hq : (1 : ℝ) < 2 := by norm_num
  have hd := (parts hq hr.le).2
  constructor
  · rw [ratio_eq hq hr.le, div_pow, div_eq_iff (pow_pos hd 2).ne']
    unfold num den
    linear_combination ((1+√5)/2)^2 / 4 * h
  · linarith

/-- All three cases, including at the turning point. -/
def SameSign (u v : ℝ) : Prop :=
  (u < 0 ↔ v < 0) ∧ (u = 0 ↔ v = 0) ∧ (0 < u ↔ 0 < v)

private theorem same_sign_mul {w v : ℝ} (hw : 0 < w) : SameSign (w * v) v := by
  unfold SameSign
  exact ⟨by simpa only [mul_zero] using (show w * v < w * 0 ↔ v < 0 from mul_lt_mul_iff_right₀ hw), by simp [hw.ne'], mul_pos_iff_of_pos_left hw⟩

theorem finite_sign {q r : ℝ} (hq : 1 < q) (hr : 0 < r) :
    SameSign (deriv (fun y => q * log (ratio q y) - log (1+y)) r) ((2*q-1)*r^2-q) := by
  have he : deriv (fun y => q * log (ratio q y) - log (1+y)) r =
      ((q-1)*r / (num q r * den q r * (1+r))) * ((2*q-1)*r^2-q) := by
    apply HasDerivAt.deriv
    apply (finite_derivative hq hr.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy
    obtain ⟨hn, hd⟩ := parts hq hy.le
    simp only [gap, ratio_eq hq hy.le, Real.log_div hn.ne' hd.ne']
  rw [he]
  obtain ⟨hn, hd⟩ := parts hq hr.le
  have hm := sub_pos.mpr hq
  exact same_sign_mul (by positivity)

theorem infinite_sign {r : ℝ} (hr : 0 < r) :
    SameSign (deriv limitGap r) (2*r^2-1) := by
  rw [(infinite_derivative hr.le).deriv]
  exact same_sign_mul (by positivity)

end
end NTUpper
