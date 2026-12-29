import Worst.Endpoint
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# There is no second jump

The smallest positive solution of `curve x = 1/t` is the first point
where the curve reaches or falls below this height. It is increasing and
left continuous in `t`. A gap to its right limit forces a local minimum
of the curve. Only the stationary point below 2 can be such a minimum.
-/

open Filter Topology Set Neutral
namespace Worst
noncomputable section

lemma firstX_le {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (h : curve y ≤ 1/t) :
    firstX t ≤ y := by
  have hz := one_div_pos.mpr ht
  have hp := Real.exp_pos (-y)
  have he : Real.exp (-y) ≤ Real.exp (-1/(1/t + 2*Real.exp (-y))) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    rw [curve, sub_le_iff_le_add] at h
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hy) h
  obtain ⟨b, hb, lim⟩ := exists_greatest hz
  have hle : Real.exp (-y) ≤ b := by
    refine ge_of_tendsto' lim fun n ↦ ?_
    induction n with
    | zero => exact Real.exp_le_one_iff.mpr (by linarith)
    | succ n ih => exact he.trans (step_mono hz hp.le ih)
  rw [← (best_spec ht).unique hb, (firstX_spec ht).2.2, Real.exp_le_exp, neg_le_neg_iff] at hle
  exact hle

lemma firstX_mono : MonotoneOn firstX (Ioi 0) := by
  intro t ht u hu htu
  obtain ⟨hp, he, -⟩ := firstX_spec hu
  exact firstX_le ht hp (he.trans_le (one_div_le_one_div_of_le ht htu))

lemma firstX_left {t : ℝ} (ht : 0 < t) : Tendsto firstX (𝓝[<] t) (𝓝 (firstX t)) := by
  have hne := Set.nonempty_Ioo.mpr ht
  have hbound : firstX t ∈ upperBounds (firstX '' Ioo 0 t) := by
    rintro _ ⟨u, hu, rfl⟩
    exact firstX_mono hu.1 ht hu.2.le
  set x := sSup (firstX '' Ioo 0 t)
  have hlim : Tendsto firstX (𝓝[<] t) (𝓝 x) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hne
      (firstX_mono.mono Ioo_subset_Ioi_self) ⟨_, hbound⟩
  have hp : 0 < x := by
    obtain ⟨u, hu⟩ := hne
    exact (firstX_spec hu.1).1.trans_le (le_csSup ⟨_, hbound⟩ (mem_image_of_mem _ hu))
  have hl : Tendsto (fun u ↦ curve (firstX u)) (𝓝[<] t) (𝓝 (curve x)) :=
    (curve_deriv hp).continuousAt.tendsto.comp hlim
  have hr : Tendsto (fun u : ℝ ↦ 1/u) (𝓝[<] t) (𝓝 (1/t)) :=
    tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) ht.ne'
  have eq : curve x = 1/t := by
    refine tendsto_nhds_unique hl (hr.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu using (firstX_spec hu.1).2.1.symm
  have ex : x = firstX t :=
    le_antisymm (csSup_le (hne.image _) hbound) (firstX_le ht hp eq.le)
  exact ex ▸ hlim

/-- Above 2 the ratio is strictly increasing, including from the endpoint. -/
private lemma strict_ratio {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    Real.exp x * y^2 < Real.exp y * x^2 := by
  have h1 := Real.add_one_lt_exp (show (y-x)/2 ≠ 0 by linarith)
  have e : Real.exp y = Real.exp x * Real.exp ((y-x)/2)^2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h2 : y < Real.exp ((y-x)/2) * x := by nlinarith
  have h3 := pow_lt_pow_left₀ h2 (by linarith) two_ne_zero
  rw [e, mul_assoc, ← mul_pow]
  exact mul_lt_mul_of_pos_left h3 (Real.exp_pos x)

lemma corner_unique {X Y : ℝ} (hx : 0 < X) (hx2 : X ≤ 2) (ex : Real.exp X = 2*X^2)
    (hy : 0 < Y) (hy2 : Y ≤ 2) (ey : Real.exp Y = 2*Y^2) : X = Y := by
  rcases lt_trichotomy X Y with h | h | h
  · have := ratio_anti hx h hy2
    rw [ex, ey] at this
    nlinarith
  · exact h
  · have := ratio_anti hy h hx2
    rw [ex, ey] at this
    nlinarith

lemma firstX_right {t : ℝ} (ht : 0 < t) :
    ∃ x, Tendsto firstX (𝓝[>] t) (𝓝 x) ∧ firstX t ≤ x ∧
      ∀ y ∈ Ioo (0:ℝ) x, curve (firstX t) ≤ curve y := by
  have hne := Set.nonempty_Ioo.mpr (show t < t+1 by linarith)
  have hbound : firstX t ∈ lowerBounds (firstX '' Ioo t (t+1)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact firstX_mono ht (ht.trans hu.1) hu.1.le
  have hs : Ioo t (t+1) ⊆ Ioi 0 := fun _ h ↦ ht.trans h.1
  set x := sInf (firstX '' Ioo t (t+1))
  have hlim : Tendsto firstX (𝓝[>] t) (𝓝 x) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hne (firstX_mono.mono hs) ⟨_, hbound⟩
  refine ⟨x, hlim, le_csInf (hne.image _) hbound, fun y hy ↦ ?_⟩
  rw [(firstX_spec ht).2.1]
  have hr : Tendsto (fun u : ℝ ↦ 1/u) (𝓝[>] t) (𝓝 (1/t)) :=
    tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) ht.ne'
  refine le_of_tendsto hr ?_
  filter_upwards [Ioo_mem_nhdsGT (show t < t+1 by linarith)] with u hu
  have hyu : y < firstX u := hy.2.trans_le (csInf_le ⟨_, hbound⟩ (mem_image_of_mem _ hu))
  exact le_of_not_ge (fun h ↦ hyu.not_ge (firstX_le (ht.trans hu.1) hy.1 h))

lemma firstX_right_eq {t X : ℝ} (ht : 0 < t) (hx : 1 < X) (hx2 : X < 2)
    (ex : Real.exp X = 2*X^2) (hne : t ≠ X^2/(X-1)) :
    Tendsto firstX (𝓝[>] t) (𝓝 (firstX t)) := by
  obtain ⟨x, hlim, hle, hmin⟩ := firstX_right ht
  rcases hle.eq_or_lt with he | h
  · rwa [he]
  obtain ⟨hp, hc, -⟩ := firstX_spec ht
  have hm : IsLocalMin curve (firstX t) :=
    (show IsMinOn curve (Ioo 0 x) (firstX t) from fun y hy ↦ hmin y hy).isLocalMin
      (Ioo_mem_nhds hp h)
  have hd := hm.hasDerivAt_eq_zero (curve_deriv hp)
  have ef : Real.exp (firstX t) = 2*(firstX t)^2 := by
    have hh := (div_eq_zero_iff.mp hd).resolve_right (by positivity)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (Real.exp_pos _).ne')).symm
  have hf : firstX t < 2 := by
    by_contra! h2
    obtain ⟨y, hty, hyx⟩ := exists_between h
    apply (hmin y ⟨hp.trans hty, hyx⟩).not_gt
    refine curve_strictAnti hp hty fun u hu ↦ ?_
    have h3 := strict_ratio h2 hu.1
    rw [ef] at h3
    exact lt_of_mul_lt_mul_right (by linarith : 2*u^2*(firstX t)^2 <
      Real.exp u * (firstX t)^2) (sq_nonneg _)
  have he := corner_unique hp hf.le ef (by linarith : 0 < X) hx2.le ex
  rw [he, curve, Real.exp_neg, ex] at hc
  exfalso
  apply hne
  have hx0 : 0 < X := by linarith
  have hx1 : 0 < X-1 := by linarith
  field_simp at hc ⊢
  linarith

lemma high_form {t : ℝ} (ht : 0 < t) (h : ¬ Below t ∨ Crossing t) :
    worstValue t = 2*firstX t*Real.exp (-firstX t) := by
  obtain ⟨hp, he, hb⟩ := firstX_spec ht
  rw [omega_high ht h, ← he, curve, hb, sub_add_cancel]
  field_simp

lemma high_limit {x : ℝ} {l : Filter ℝ} (hl : Tendsto firstX l (𝓝 x))
    (h : ∀ᶠ u in l, 0 < u ∧ (¬ Below u ∨ Crossing u)) :
    Tendsto worstValue l (𝓝 (2*x*Real.exp (-x))) := by
  refine ((hl.const_mul 2).mul hl.neg.rexp).congr' ?_
  filter_upwards [h] with u hu using (high_form hu.1 hu.2).symm

lemma value_left {t : ℝ} (ht : 0 < t) :
    Tendsto worstValue (𝓝[<] t) (𝓝 (worstValue t)) := by
  obtain ⟨τ, hτ, -, -, -, h⟩ := crossing_exists
  rcases le_or_gt t τ with hle | hgt
  · rw [omega_low ht ((h t ht).mpr hle)]
    have hc : ContinuousAt (fun u : ℝ ↦ 1-1/√(1+4*u)) t := by fun_prop (disch := positivity)
    refine hc.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu using
      (omega_low hu.1 ((h u hu.1).mpr (hu.2.le.trans hle))).symm
  · rw [high_form ht (.inl (mt (h t ht).mp hgt.not_ge))]
    refine high_limit (firstX_left ht) ?_
    filter_upwards [Ioo_mem_nhdsLT hgt] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact ⟨hu0, .inl (mt (h u hu0).mp hu.1.not_ge)⟩

lemma value_right {t X : ℝ} (ht : 0 < t) (hx : 1 < X) (hx2 : X < 2)
    (ex : Real.exp X = 2*X^2) (hne : t ≠ X^2/(X-1)) :
    Tendsto worstValue (𝓝[>] t) (𝓝 (worstValue t)) := by
  obtain ⟨τ, -, -, eτ, -, h⟩ := crossing_exists
  rcases lt_or_ge t τ with hlt | hge
  · rw [omega_low ht ((h t ht).mpr hlt.le)]
    have hc : ContinuousAt (fun u : ℝ ↦ 1-1/√(1+4*u)) t := by fun_prop (disch := positivity)
    refine hc.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu using
      (omega_low (ht.trans hu.1) ((h u (ht.trans hu.1)).mpr hu.2.le)).symm
  · have hb : ¬ Below t ∨ Crossing t := by
      rcases hge.eq_or_lt with e | e
      · exact .inr (e ▸ eτ)
      · exact .inl (mt (h t ht).mp e.not_ge)
    rw [high_form ht hb]
    refine high_limit (firstX_right_eq ht hx hx2 ex hne) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 := ht.trans (show t < u from hu)
    exact ⟨hu0, .inl (mt (h u hu0).mp (hge.trans_lt hu).not_ge)⟩

end
end Worst
