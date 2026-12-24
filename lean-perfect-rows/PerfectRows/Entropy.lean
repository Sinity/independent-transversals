module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PerfectRows.Polytope

/-!
# The largest entropy with given marginals

`entMax K p` is the largest entropy of a random independent set with marginals `p`. It is lower
semicontinuous for a perfect graph (`lt_entMax`). Near the marginals of a law `μ` with the largest
entropy it is bounded above by a smooth function (`ent_le`).
-/

@[expose] public noncomputable section
open Finset Filter Topology Real
open scoped Classical
namespace PerfectRows

variable {V : Type*} [Fintype V] {K : SimpleGraph V} {μ ν : Finset V → ℝ} {p q : V → ℝ}

/-- The entropy of `μ`. -/
def ent (μ : Finset V → ℝ) : ℝ := ∑ T, negMulLog (μ T)

/-- `μ` has the largest entropy of all laws with marginals `p`. -/
def IsMaxLaw (K : SimpleGraph V) (μ : Finset V → ℝ) (p : V → ℝ) : Prop :=
  IsLaw K μ p ∧ ∀ ν, IsLaw K ν p → ent ν ≤ ent μ

theorem IsLaw.le_one (h : IsLaw K μ p) (T : Finset V) : μ T ≤ 1 :=
  h.sum ▸ single_le_sum (fun T _ => h.nonneg T) (mem_univ T)

theorem IsLaw.ent_nonneg (h : IsLaw K μ p) : 0 ≤ ent μ :=
  sum_nonneg fun T _ => negMulLog_nonneg (h.nonneg T) (h.le_one T)

theorem exists_isMaxLaw (hK : Perfect K) (hp : Poly K p) : ∃ μ, IsMaxLaw K μ p := by
  have hc : IsCompact {μ | IsLaw K μ p} := by
    have h1 : IsClosed {μ : Finset V → ℝ | ∀ v, ∑ T, μ T * ind T v = p v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
    refine ((isCompact_laws (K := K)).inter_right h1).of_isClosed_subset ?_ ?_
    · have : {μ | IsLaw K μ p} = {μ : Finset V → ℝ |
          (∀ T, 0 ≤ μ T) ∧ ∑ T, μ T = 1 ∧ ∀ T, ¬Indep K T → μ T = 0} ∩
            {μ : Finset V → ℝ | ∀ v, ∑ T, μ T * ind T v = p v} := by
        ext μ
        exact ⟨fun h => ⟨⟨h.nonneg, h.sum, h.indep⟩, h.marg⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
      rw [this]
      exact (isCompact_laws (K := K)).isClosed.inter h1
    · exact fun μ h => ⟨⟨h.nonneg, h.sum, h.indep⟩, h.marg⟩
  have hcont : Continuous (ent (V := V)) :=
    continuous_finsetSum _ fun T _ => continuous_negMulLog.comp (continuous_apply T)
  obtain ⟨μ, h1, h2⟩ := hc.exists_isMaxOn (exists_law hK hp) hcont.continuousOn
  exact ⟨μ, h1, fun ν hν => h2 hν⟩

/-- The largest entropy of a law with marginals `p`. -/
def entMax (K : SimpleGraph V) (p : V → ℝ) : ℝ :=
  if h : ∃ μ, IsMaxLaw K μ p then ent h.choose else 0

theorem entMax_eq (h : IsMaxLaw K μ p) : entMax K p = ent μ := by
  have h' : ∃ μ, IsMaxLaw K μ p := ⟨μ, h⟩
  rw [entMax, dite_eq_left h']
  exact le_antisymm (h.2 _ h'.choose_spec.1) (h'.choose_spec.2 _ h.1)

theorem ent_le_entMax (hK : Perfect K) (h : IsLaw K μ p) : ent μ ≤ entMax K p := by
  obtain ⟨ν, hν⟩ := exists_isMaxLaw hK h.poly
  rw [entMax_eq hν]
  exact hν.2 μ h

/-- Mixtures of laws. -/
theorem IsLaw.mix (h : IsLaw K μ p) (h' : IsLaw K ν q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsLaw K (fun T => (1 - t) * μ T + t * ν T) fun v => (1 - t) * p v + t * q v where
  nonneg T := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (h.nonneg T)) (mul_nonneg h0 (h'.nonneg T))
  sum := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.sum, h'.sum]; ring
  indep T hT := by rw [h.indep T hT, h'.indep T hT]; ring
  marg v := by
    rw [← h.marg, ← h'.marg, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring

theorem ent_mix (h : IsLaw K μ p) (h' : IsLaw K ν q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * ent μ + t * ent ν ≤ ent fun T => (1 - t) * μ T + t * ν T := by
  unfold ent
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (h.nonneg T)) (Set.mem_Ici.mpr (h'.nonneg T))
    (sub_nonneg.mpr h1) h0 (by ring)
  simpa only [smul_eq_mul] using this

/-- Near `p` only the conditions matter that are sharp at `p`. -/
theorem eventually_poly (hp : Poly K p) : ∀ᶠ q in 𝓝 p, (∀ v, p v = 0 → 0 ≤ q v) →
    (∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, p v = 1 → ∑ v ∈ A, q v ≤ 1) →
    Poly K q := by
  have h1 : ∀ᶠ q : V → ℝ in 𝓝 p, ∀ v, 0 < p v → 0 < q v := eventually_all.mpr fun v => by
    by_cases h : 0 < p v
    · filter_upwards [(continuous_apply v).continuousAt.eventually (lt_mem_nhds h)] with q hq _
      exact hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have h2 : ∀ᶠ q : V → ℝ in 𝓝 p, ∀ A : Finset V, ∑ v ∈ A, p v < 1 → ∑ v ∈ A, q v < 1 :=
    eventually_all.mpr fun A => by
      by_cases h : ∑ v ∈ A, p v < 1
      · have hc : Continuous fun q : V → ℝ => ∑ v ∈ A, q v := by fun_prop
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq _
        exact hq
      · exact Eventually.of_forall fun q h' => absurd h' h
  filter_upwards [h1, h2] with q h1 h2 h3 h4
  refine ⟨fun v => ?_, fun A hA => ?_⟩
  · rcases (hp.1 v).eq_or_lt with h | h
    exacts [h3 v h.symm, (h1 v h).le]
  · rcases (hp.2 A hA).eq_or_lt with h | h
    exacts [h4 A hA h, (h2 A h).le]

theorem lt_entMax (hK : Perfect K) (hp : Poly K p) {y : ℝ} (hy : y < entMax K p) :
    ∀ᶠ q in 𝓝 p, Poly K q → y < entMax K q := by
  obtain ⟨μ, hμ⟩ := exists_isMaxLaw hK hp
  rw [entMax_eq hμ] at hy
  have hc : Continuous fun t : ℝ => (1 - t) * ent μ := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), y < (1 - t) * ent μ :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hy)))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t, h1, h2, h0⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  replace h0 : 0 < t := h0
  have hc2 : Continuous fun q : V → ℝ => fun v => p v + t⁻¹ * (q v - p v) := by fun_prop
  have h3 := hc2.continuousAt (x := p)
  have h4 : (fun v => p v + t⁻¹ * (p v - p v)) = p := by ext v; ring
  rw [ContinuousAt, h4] at h3
  filter_upwards [h3.eventually (eventually_poly hp)] with q h5 hq
  obtain ⟨ν, hν⟩ := exists_law hK (h5 (fun v hv => by
      rw [hv, sub_zero, zero_add]; exact mul_nonneg (inv_nonneg.mpr h0.le) (hq.1 v))
    fun A hA h => by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h]
      have := mul_nonneg (inv_nonneg.mpr h0.le) (sub_nonneg.mpr (hq.2 A hA))
      linarith)
  have h6 := hμ.1.mix hν h0.le h2.le
  have h7 : (fun v => (1 - t) * p v + t * (p v + t⁻¹ * (q v - p v))) = q := by
    ext v; field_simp; ring
  rw [h7] at h6
  have h8 := ent_mix hμ.1 hν h0.le h2.le
  have h9 := mul_nonneg h0.le hν.ent_nonneg
  linarith [ent_le_entMax hK h6]

/-- The law with the largest entropy charges every set that some law with the same marginals
charges. -/
theorem IsMaxLaw.support (hμ : IsMaxLaw K μ p) (hν : IsLaw K ν p) {S : Finset V} (hS : μ S = 0) :
    ν S = 0 := by
  by_contra hne
  have hpos : 0 < ν S := lt_of_le_of_ne (hν.nonneg S) (Ne.symm hne)
  have key : ∀ t : ℝ, 0 < t → t < 1 → ent ν + ν S * (-log t) ≤ ent μ := by
    intro t h0 h1
    have h2 := hμ.1.mix hν h0.le h1.le
    have h3 : (fun v => (1 - t) * p v + t * p v) = p := by ext v; ring
    rw [h3] at h2
    have h4 := hμ.2 _ h2
    have h5 : (1 - t) * ent μ + t * ent ν + ν S * negMulLog t ≤
        ent fun T => (1 - t) * μ T + t * ν T := by
      unfold ent
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← add_sum_erase _ _ (mem_univ S),
        ← add_sum_erase _ (fun T => negMulLog ((1 - t) * μ T + t * ν T)) (mem_univ S)]
      have h6 : ∑ T ∈ univ.erase S, ((1 - t) * negMulLog (μ T) + t * negMulLog (ν T)) ≤
          ∑ T ∈ univ.erase S, negMulLog ((1 - t) * μ T + t * ν T) := sum_le_sum fun T _ => by
        have := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (hμ.1.nonneg T))
          (Set.mem_Ici.mpr (hν.nonneg T)) (sub_nonneg.mpr h1.le) h0.le (by ring)
        simpa only [smul_eq_mul] using this
      have h7 : negMulLog ((1 - t) * μ S + t * ν S) =
          ν S * negMulLog t + t * negMulLog (ν S) := by
        rw [hS, mul_zero, zero_add, negMulLog_mul]
      rw [h7, hS, negMulLog_zero, mul_zero]
      linarith
    have h8 : ν S * negMulLog t = t * (ν S * (-log t)) := by unfold negMulLog; ring
    have h9 : t * (ent ν + ν S * (-log t)) ≤ t * ent μ := by linarith
    exact le_of_mul_le_mul_left h9 h0
  let M := (|ent μ - ent ν| + 1) / ν S
  have hM : 0 < M := by positivity
  have h := key (exp (-M)) (exp_pos _) (exp_lt_one_iff.mpr (by linarith))
  rw [log_exp, neg_neg, mul_div_cancel₀ _ hpos.ne'] at h
  linarith [le_abs_self (ent μ - ent ν)]

theorem hasDerivAt_negMulLog_line {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → b = 0) :
    HasDerivAt (fun t => negMulLog (a + t * b)) ((-log a - 1) * b) 0 := by
  rcases ha.eq_or_lt with h | h
  · rw [hb h.symm]
    simpa using hasDerivAt_const (0 : ℝ) (negMulLog a)
  · have h2 : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have h3 := hasDerivAt_negMulLog (x := a + 0 * b) (by simpa using h.ne')
    have h4 := h3.comp (0 : ℝ) h2
    refine h4.congr_deriv ?_
    simp

/-- The logarithm of the law with the largest entropy is orthogonal to all changes that keep the
marginals. -/
theorem IsMaxLaw.sum_log (hμ : IsMaxLaw K μ p) {ξ : Finset V → ℝ} (h0 : ∀ T, μ T = 0 → ξ T = 0)
    (h1 : ∑ T, ξ T = 0) (h2 : ∀ v, ∑ T, ξ T * ind T v = 0) : ∑ T, ξ T * log (μ T) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ T, negMulLog (μ T + t * ξ T))
      (∑ T, (-log (μ T) - 1) * ξ T) 0 :=
    HasDerivAt.fun_sum fun T _ => hasDerivAt_negMulLog_line (hμ.1.nonneg T) (h0 T)
  have hm : IsLocalMax (fun t : ℝ => ∑ T, negMulLog (μ T + t * ξ T)) 0 := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ T, 0 ≤ μ T + t * ξ T := eventually_all.mpr fun T => by
      rcases (hμ.1.nonneg T).eq_or_lt with h | h
      · exact Eventually.of_forall fun t => by rw [← h, h0 T h.symm]; simp
      · have hc : Continuous fun t : ℝ => μ T + t * ξ T := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))] with t ht
        exact ht.le
    filter_upwards [h3] with t ht
    have h4 : IsLaw K (fun T => μ T + t * ξ T) p := ⟨ht,
      by rw [sum_add_distrib, ← mul_sum, h1, hμ.1.sum]; ring,
      fun T hT => by rw [hμ.1.indep T hT, h0 T (hμ.1.indep T hT)]; ring,
      fun v => by
        simp only [add_mul, mul_assoc]
        rw [sum_add_distrib, ← mul_sum, h2, hμ.1.marg]; ring⟩
    simpa [ent] using hμ.2 _ h4
  have h5 := hm.hasDerivAt_eq_zero hd
  have h6 : ∑ T, (-log (μ T) - 1) * ξ T = -∑ T, ξ T * log (μ T) - ∑ T, ξ T := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  linarith

theorem negMulLog_le {x g : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (h : g = 0 → x = 0) :
    negMulLog x ≤ -(x * log g) + (g - x) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hg
  have hg0 : 0 < g := lt_of_le_of_ne hg fun h' => h0.ne' (h h'.symm)
  have h1 := log_le_sub_one_of_pos (div_pos hg0 h0)
  rw [log_div hg0.ne' h0.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 h0.le
  have h3 : x * (g / x - 1) = g - x := by field_simp
  unfold negMulLog
  linarith

/-- An upper bound for the entropy of all laws with the marginals `p + t * δ`, for small `t`. -/
theorem ent_le (hμ : IsMaxLaw K μ p) {ζ : Finset V → ℝ} {δ : V → ℝ} (h0 : ∑ T, μ T * ζ T = 0)
    (hδ : ∀ v, ∑ T, μ T * ζ T * ind T v = δ v) :
    ∃ a : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), IsLaw K (fun T => μ T * (1 + t * ζ T)) (fun v => p v + t * δ v) ∧
      ∀ ν, IsLaw K ν (fun v => p v + t * δ v) →
        ent ν ≤ ent μ + t * a - t * ∑ T, ν T * ζ T + log (∑ T, μ T * exp (t * ζ T)) := by
  refine ⟨-∑ T, μ T * ζ T * log (μ T), ?_⟩
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ T, |t * ζ T| < 1 := eventually_all.mpr fun T => by
    have hc : Continuous fun t : ℝ => |t * ζ T| := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have law : ∀ t : ℝ, (∀ T, 0 ≤ 1 + t * ζ T) →
      IsLaw K (fun T => μ T * (1 + t * ζ T)) fun v => p v + t * δ v := fun t ht =>
    ⟨fun T => mul_nonneg (hμ.1.nonneg T) (ht T), by
      have : ∀ T, μ T * (1 + t * ζ T) = μ T + t * (μ T * ζ T) := fun T => by ring
      simp only [this]
      rw [sum_add_distrib, ← mul_sum, h0, hμ.1.sum]; ring,
      fun T hT => by rw [hμ.1.indep T hT, zero_mul], fun v => by
      have : ∀ T, μ T * (1 + t * ζ T) * ind T v = μ T * ind T v + t * (μ T * ζ T * ind T v) :=
        fun T => by ring
      simp only [this]
      rw [sum_add_distrib, ← mul_sum, hδ, hμ.1.marg]⟩
  filter_upwards [h1] with t ht
  have hp : IsLaw K (fun T => μ T * (1 + t * ζ T)) fun v => p v + t * δ v :=
    law t fun T => by linarith [(abs_lt.mp (ht T)).1]
  refine ⟨hp, fun ν hν => ?_⟩
  have hm := law (-t) fun T => by linarith [(abs_lt.mp (ht T)).2]
  have supp : ∀ T, μ T = 0 → ν T = 0 := fun T hT => by
    have h2 := hν.mix hm (t := 1 / 2) (by norm_num) (by norm_num)
    have h3 : (fun v => (1 - 1 / 2 : ℝ) * (p v + t * δ v) + 1 / 2 * (p v + -t * δ v)) = p := by
      ext v; ring
    rw [h3] at h2
    have h4 := hμ.support h2 hT
    simp only [hT, zero_mul, mul_zero, add_zero] at h4
    linarith
  have hlog : ∑ T, (ν T - μ T * (1 + t * ζ T)) * log (μ T) = 0 := by
    refine hμ.sum_log (fun T hT => by rw [hT, supp T hT]; ring) ?_ fun v => ?_
    · rw [sum_sub_distrib, hν.sum, hp.sum, sub_self]
    · simp only [sub_mul]
      rw [sum_sub_distrib, hν.marg, hp.marg, sub_self]
  set Z := ∑ T, μ T * exp (t * ζ T) with hZ
  have Z0 : 0 < Z := by
    have h2 : 0 ≤ Z := sum_nonneg fun T _ => mul_nonneg (hμ.1.nonneg T) (exp_pos _).le
    refine lt_of_le_of_ne h2 fun h3 => ?_
    have h4 := (sum_eq_zero_iff_of_nonneg fun T _ =>
      mul_nonneg (hμ.1.nonneg T) (exp_pos (t * ζ T)).le).mp h3.symm
    have h5 : ∑ T, μ T = 0 := sum_eq_zero fun T hT =>
      (mul_eq_zero.mp (h4 T hT)).resolve_right (exp_pos _).ne'
    rw [hμ.1.sum] at h5
    exact one_ne_zero h5
  have step : ∀ T, negMulLog (ν T) ≤
      -(ν T * log (μ T)) - t * (ν T * ζ T) + ν T * log Z + (μ T * exp (t * ζ T) / Z - ν T) := by
    intro T
    have h2 := negMulLog_le (g := μ T * exp (t * ζ T) / Z) (hν.nonneg T)
      (div_nonneg (mul_nonneg (hμ.1.nonneg T) (exp_pos _).le) Z0.le) fun h => by
        refine supp T ?_
        rcases div_eq_zero_iff.mp h with h | h
        exacts [(mul_eq_zero.mp h).resolve_right (exp_pos _).ne', absurd h Z0.ne']
    refine h2.trans (le_of_eq ?_)
    by_cases h3 : μ T = 0
    · rw [supp T h3]; ring
    · rw [log_div (mul_ne_zero h3 (exp_pos _).ne') Z0.ne', log_mul h3 (exp_pos _).ne', log_exp]
      ring
  have h6 := sum_le_sum fun T (_ : T ∈ univ) => step T
  have h7 : ∑ T, ν T * log (μ T) = ∑ T, μ T * log (μ T) + t * ∑ T, μ T * ζ T * log (μ T) := by
    rw [mul_sum, ← sum_add_distrib, ← sub_eq_zero, ← sum_sub_distrib, ← hlog]
    exact sum_congr rfl fun T _ => by ring
  have h8 : ent μ = -∑ T, μ T * log (μ T) := by
    rw [ent, ← sum_neg_distrib]
    exact sum_congr rfl fun T _ => by unfold negMulLog; ring
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, ← sum_div,
    hν.sum] at h6
  rw [← hZ, div_self Z0.ne', h7] at h6
  rw [h8]
  change ent ν ≤ _ at h6
  linarith

end PerfectRows
