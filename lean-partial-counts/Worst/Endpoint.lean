import Worst.Jump

/-!
# The threshold, with both formulae at the endpoint

Write `s = par t`, so that `t = s(1+s)`, and `r = s/(1+s)`. At the crossing
the candidate `1-r` solves the exponential equation. Any larger solution
would give a second point of the same height on the strictly decreasing
initial segment of `curve`.
-/

open Neutral Set Filter Topology
namespace Worst
noncomputable section

def worstValue (t : ℝ) : ℝ := sInf (rowValues t)
def best (t : ℝ) : ℝ := sSup (Sol (1/t))
def firstX (t : ℝ) : ℝ := -Real.log (best t)
def frac (t : ℝ) : ℝ := par t / (1 + par t)
def Crossing (t : ℝ) : Prop := t / √(1+4*t) = Real.log ((1+√(1+4*t))/2)

theorem best_spec {t : ℝ} (ht : 0 < t) : IsGreatest (Sol (1/t)) (best t) := by
  obtain ⟨b, hb, -⟩ := exists_greatest (one_div_pos.mpr ht)
  rwa [best, hb.isLUB.sSup_eq]

theorem best_open {t : ℝ} (ht : 0 < t) :
    IsGreatest {b | b ∈ Ioo (0:ℝ) 1 ∧ b = Real.exp (-1/(1/t+2*b))} (best t) := by
  have h := best_spec ht
  exact ⟨⟨⟨h.1.1, sol_lt_one (one_div_pos.mpr ht) h.1⟩, h.1.2⟩,
    fun _ hb ↦ h.2 ⟨hb.1.1, hb.2⟩⟩

theorem firstX_spec {t : ℝ} (ht : 0 < t) :
    0 < firstX t ∧ curve (firstX t) = 1/t ∧ best t = Real.exp (-firstX t) :=
  curve_of_sol (one_div_pos.mpr ht) (best_spec ht).1

lemma crossing_iff {t : ℝ} (ht : 0 < t) :
    Crossing t ↔ rate (par t) = Real.log (1 + par t) := by
  obtain ⟨-, h1, h2, h3⟩ := par_spec ht
  rw [Crossing, rate, h1, h2, h3]

lemma crossing_unique {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (et : Crossing t) (eu : Crossing u) : t = u := by
  obtain ⟨s, -, h⟩ := NTUpper.infinite_threshold
  obtain ⟨pt, qt, -⟩ := par_spec ht
  obtain ⟨pu, qu, -⟩ := par_spec hu
  have a := (h _ pt).1.mp ((crossing_iff ht).mp et)
  have b := (h _ pu).1.mp ((crossing_iff hu).mp eu)
  rw [← qt, ← qu, a, b]

private lemma upper :
    ¬ Below ((13223254/10000000 : ℝ) * (1 + 13223254/10000000)) := by
  rw [below_param (by norm_num), not_le, Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (rate_pos (by norm_num)).le 14)
  unfold rate
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem crossing_exists : ∃ τ : ℝ, 3.070868 < τ ∧ τ < 3.07087 ∧
    Crossing τ ∧ (∀ t, 0 < t → (Crossing t ↔ t = τ)) ∧
    ∀ t, 0 < t → (Below t ↔ t ≤ τ) := by
  obtain ⟨s, h1, h2, e, -, h⟩ := threshold
  have hs : 0 < s := by linarith
  have hp : 0 < s*(1+s) := by positivity
  have he : Crossing (s*(1+s)) := by rwa [crossing_iff hp, par_eq hs]
  have hu := not_le.mp (mt (h _ (by norm_num)).mpr upper)
  refine ⟨_, by norm_num; nlinarith, hu.trans (by norm_num), he, fun t ht ↦ ?_, h⟩
  exact ⟨fun et ↦ crossing_unique ht hp et he, fun eq ↦ eq.symm ▸ he⟩

theorem frac_spec {t : ℝ} (ht : 0 < t) :
    frac t ∈ Ioo (0:ℝ) 1 ∧ t = frac t/(1-frac t)^2 ∧
    ∀ r ∈ Ioo (0:ℝ) 1, t = r/(1-r)^2 → r = frac t := by
  obtain ⟨hs, he, -⟩ := par_spec ht
  have hf : 1 - frac t = 1/(1+par t) := by rw [frac]; field_simp; ring
  refine ⟨⟨by unfold frac; positivity, by linarith [one_div_pos.mpr (show 0 < 1+par t by positivity)]⟩,
    ?_, fun r hr h ↦ ?_⟩
  · rw [hf, frac]
    field_simp
    linarith
  · have hr' : 0 < 1-r := sub_pos.mpr hr.2
    have hu := div_pos hr.1 hr'
    have h' : t = r/(1-r)*(1+r/(1-r)) := by rw [h]; field_simp; ring
    rw [frac, h', par_eq hu]
    field_simp
    ring

lemma long_value {t : ℝ} (ht : 0 < t) :
    2*(1-frac t)/(1/t+2*(1-frac t)) = 1-1/√(1+4*t) := by
  obtain ⟨hs, he, hq, -⟩ := par_spec ht
  have hf : 1 - frac t = 1/(1+par t) := by rw [frac]; field_simp; ring
  rw [hf, ← hq]
  conv_lhs => rw [show 1/t = 1/(par t * (1+par t)) by rw [he]]
  field_simp
  ring

/-- At the threshold the largest solution, not just some solution, is `1-r`. -/
theorem endpoint {t : ℝ} (ht : 0 < t) (he : Crossing t) :
    best t = 1 - frac t := by
  obtain ⟨hs, ha, -, -⟩ := par_spec ht
  have hx := rate_pos hs
  have hlog := (crossing_iff ht).mp he
  have ee : Real.exp (-rate (par t)) = 1/(1+par t) := by
    rw [hlog, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have ec : curve (rate (par t)) = 1/t := by
    rw [curve, ee, rate]
    conv_rhs => rw [← ha]
    field_simp
    ring
  have mem : Real.exp (-rate (par t)) ∈ Sol (1/t) := by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← ec, curve, sub_add_cancel, neg_div, one_div_one_div]
  have hsmall : rate (par t) < 1 := by
    obtain ⟨τ, -, hτ, -, hu, -⟩ := crossing_exists
    have h := ((hu t ht).mp he).trans_lt hτ
    have hpar : par t < 3/2 := by nlinarith
    rw [rate, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hs (sub_pos.mpr hpar)]
  obtain ⟨h0, hc, hb⟩ := firstX_spec ht
  have hf : Real.exp (-rate (par t)) = 1 - frac t := by rw [ee, frac]; field_simp; ring
  rw [← hf]
  refine le_antisymm ?_ ((best_spec ht).2 mem)
  rw [hb, Real.exp_le_exp, neg_le_neg_iff]
  by_contra! h
  have hv := curve_strictAnti h0 h fun x hxy ↦ by
    have := Real.add_one_le_exp x
    have hp := h0.trans hxy.1
    have hq := hxy.2.trans hsmall
    nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1+2*x by positivity)]
  rw [ec, hc] at hv
  exact lt_irrefl _ hv

/-- The long-ring value is sharp below and at the scalar crossing. -/
theorem low_value {t : ℝ} (ht : 0 < t) (hl : Below t) :
    IsGLB (rowValues t) (1-1/√(1+4*t)) ∧
    ∀ p ∈ rowValues t, 1-1/√(1+4*t) < p := by
  have hlo : ∀ p ∈ rowValues t, 1-1/√(1+4*t) < p := by
    rintro p ⟨R, L, _, _, G, m, i, hG, rfl⟩
    exact occupancy_gt hG ht hl i
  refine ⟨⟨fun p hp ↦ (hlo p hp).le, fun c hc ↦ ?_⟩, hlo⟩
  obtain ⟨hp, e1, e2, -⟩ := par_spec ht
  have lim := iter_tendsto hp
  rw [e1] at lim
  refine (le_limit ht hc (by linarith) lim (.of_forall fun n ↦
    ⟨1, 1, gad_iter (by positivity) le_rfl n⟩)).trans_eq ?_
  rw [← e2]
  conv_lhs => rw [show 1/t = 1/(par t * (1+par t)) by rw [e1]]
  field_simp
  ring

theorem high_value {t : ℝ} (ht : 0 < t) (hl : ¬ Below t) :
    IsGLB (rowValues t) (2*best t/(1/t+2*best t)) ∧
    ∀ p ∈ rowValues t, 2*best t/(1/t+2*best t) < p := by
  obtain ⟨τ, -, -, lo, hi⟩ := worst_row
  have h : τ < t := by
    by_contra! he
    obtain ⟨R, _, G, m, i, hG, hp⟩ := exists_violation ht hl
    exact hp.not_ge ((lo t ht he).1.1 (show occupancy G m t i ∈ rowValues t from
      ⟨R, _, _, _, G, m, i, hG, rfl⟩))
  obtain ⟨b, hb, h1, h2⟩ := hi t h
  rw [(best_spec ht).unique hb]
  exact ⟨h1, h2⟩

theorem omega_spec {t : ℝ} (ht : 0 < t) :
    IsGLB (rowValues t) (worstValue t) ∧ ∀ p ∈ rowValues t, worstValue t < p := by
  by_cases h : Below t
  · have v := low_value ht h
    rw [worstValue, v.1.sInf_eq]
    exact v
  · have v := high_value ht h
    rw [worstValue, v.1.sInf_eq]
    exact v

theorem omega_low {t : ℝ} (ht : 0 < t) (h : Below t) :
    worstValue t = 1-1/√(1+4*t) := (low_value ht h).1.sInf_eq

theorem omega_high {t : ℝ} (ht : 0 < t) (h : ¬ Below t ∨ Crossing t) :
    worstValue t = 2*best t/(1/t+2*best t) := by
  rcases h with h | h
  · exact (high_value ht h).1.sInf_eq
  · rw [endpoint ht h, long_value ht]
    exact omega_low ht (le_of_eq h)

end
end Worst
