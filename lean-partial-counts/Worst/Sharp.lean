import Activity.Digits
import Worst.Avoid

/-!
# The worst row, for every activity

`rowValues t` are the probabilities, at activity `t`, that one row is used, over all finite systems and all
rows. Up to the threshold their infimum is the value of long rings. Above it the infimum is
`2 b / (1 / t + 2 b)` for the largest solution `b` of `b = exp (-1 / (1 / t + 2 b))`. It is never attained.
-/

open Finset Function Neutral Filter Topology
open scoped Classical

namespace Worst

/-- The probabilities that one row is used, at activity `t`. -/
def rowValues (t : ℝ) : Set ℝ :=
  {p | ∃ (R : Type) (L : R → Type) (_ : Fintype R) (_ : ∀ r, Fintype (L r))
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (i : R), IsSystem G m ∧
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x = p}

/-- The solutions of the equation for `b`. -/
def Sol (z : ℝ) : Set ℝ := {b | 0 < b ∧ b = Real.exp (-1/(z+2*b))}

/-! ### Examples -/

/-- One row over two copies of a gadget. -/
theorem value_of_gad {t : ℝ} (ht : 0 < t) {q c : ℕ} {X : ℝ} (hX : 0 < X) (hG : Gad q c (1/t) 1 X) :
    2/X/(1/t+2/X) ∈ rowValues t := by
  obtain ⟨R, _, G, m, S, s, i, k, p, n, c⟩ := hG
  have hsys := isSystem_cone s i k le_rfl zero_le_one
  refine ⟨Option (R ⊕ R), _, inferInstance, inferInstance, _, _, none, hsys, ?_⟩
  change occupancy _ _ _ _ = _
  have hz : 0 < 1/t := by positivity
  have hC' : 0 < FreeLabel.count G (off S m) (fun _ ↦ 1/t) univ :=
    FreeLabel.count_pos (off_nonneg s.nonneg S) (fun _ ↦ hz) _
  rw [occupancy_eq hsys.nonneg ht, count_links, count_cone _ _ _ _ _ _ (by simp), count_union, c]
  simp only [notMem_erase, ite_false, zero_mul, sum_const_zero, add_zero, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize FreeLabel.count G (off S m) (fun _ ↦ 1/t) univ = C at hC'
  field_simp
  ring

/-- A lower bound of all values is a lower bound of the limits of gadgets. -/
theorem le_limit {t c Y : ℝ} (ht : 0 < t) (hc : c ∈ lowerBounds (rowValues t)) (hY : 0 < Y)
    {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 Y)) (hG : ∀ᶠ n in atTop, ∃ q c, Gad q c (1/t) 1 (X n)) :
    c ≤ 2/Y/(1/t+2/Y) := by
  have h1 : Tendsto (fun n ↦ 2/X n) atTop (𝓝 (2/Y)) := tendsto_const_nhds.div hX hY.ne'
  have h2 : Tendsto (fun n ↦ 2/X n/(1/t+2/X n)) atTop (𝓝 (2/Y/(1/t+2/Y))) :=
    h1.div (h1.const_add _) (by positivity)
  refine ge_of_tendsto h2 ?_
  filter_upwards [hG, hX.eventually (lt_mem_nhds hY)] with n ⟨q, d, hg⟩ hn
  exact hc (value_of_gad ht hn hg)

/-- `q` trees whose first labels have mass `1 / q`, `n` levels deep. -/
noncomputable def tree (z : ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 + 1/(q:ℝ)/(z + (2-1/(q:ℝ))/tree z q n))^q

lemma tree_pos {z : ℝ} (hz : 0 < z) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 < tree z q n := by
  have h1 : 1/(q:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hq
  have h2 : 0 < 2-1/(q:ℝ) := by linarith
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [tree]; positivity

lemma gad_tree {z : ℝ} (hz : 0 < z) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : Gad q q z 1 (tree z q n) := by
  have h1 : 1/(q:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hq
  have h0 : (q:ℝ) ≠ 0 := by positivity
  induction n with
  | zero => exact (gad_empty q z).mono zero_le_one (Nat.zero_le q)
  | succ n ih =>
    have := (ih.cone hz (tree_pos hz hq n) le_rfl hq (by positivity) h1).pow q
    rwa [mul_one_div_cancel h0, mul_one] at this

/-- The same with infinitely many trees, as avoidance probability. -/
noncomputable def level (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => Real.exp (-1/(z+2*level z n))

lemma level_pos (z : ℝ) (n : ℕ) : 0 < level z n := by
  cases n with
  | zero => exact one_pos
  | succ n => exact Real.exp_pos _

lemma tree_tendsto {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Tendsto (fun q ↦ tree z q n) atTop (𝓝 (1/level z n)) := by
  induction n with
  | zero => simp [tree, level]
  | succ n ih =>
    have hl := level_pos z n
    have hinv : Tendsto (fun q : ℕ ↦ 1/(q:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun q : ℕ ↦ 1/(z + (2-1/(q:ℝ))/tree z q n)) atTop
        (𝓝 (1/(z + (2-0)/(1/level z n)))) := by
      refine Tendsto.div tendsto_const_nhds
        (((tendsto_const_nhds.sub hinv).div ih (by positivity)).const_add _) ?_
      norm_num
      positivity
    have e : 1/level z (n+1) = Real.exp (1/(z + (2-0)/(1/level z n))) := by
      rw [level, one_div, ← Real.exp_neg]
      congr 1
      rw [sub_zero, div_div_eq_mul_div, div_one]
      ring
    rw [e]
    simp only [tree]
    refine Real.tendsto_one_add_pow_exp_of_tendsto (h1.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with q hq
    have : (q:ℝ) ≠ 0 := by positivity
    rw [← mul_div_assoc, mul_one_div_cancel this]

/-! ### The largest solution -/

lemma step_mono {z x y : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-1/(z+2*x)) ≤ Real.exp (-1/(z+2*y)) := by
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma level_anti {z : ℝ} (hz : 0 < z) : Antitone (level z) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    change Real.exp (-1/(z+2*1)) ≤ 1
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  | succ n ih => exact step_mono hz (level_pos z _).le ih

lemma sol_lt_one {z b : ℝ} (hz : 0 < z) (hb : b ∈ Sol z) : b < 1 := by
  have h0 := hb.1
  rw [hb.2, Real.exp_lt_one_iff, neg_div, neg_lt_zero]
  positivity

lemma sol_le_level {z b : ℝ} (hz : 0 < z) (hb : b ∈ Sol z) (n : ℕ) : b ≤ level z n := by
  induction n with
  | zero => exact (sol_lt_one hz hb).le
  | succ n ih =>
    rw [hb.2, level]
    exact step_mono hz hb.1.le ih

/-- There is a largest solution, the limit of the levels. -/
theorem exists_greatest {z : ℝ} (hz : 0 < z) :
    ∃ b, IsGreatest (Sol z) b ∧ Tendsto (level z) atTop (𝓝 b) := by
  have hbd : BddBelow (Set.range (level z)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (level_pos z n).le⟩
  have hl := tendsto_atTop_ciInf (level_anti hz) hbd
  set b := ⨅ n, level z n
  have hb0 : 0 ≤ b := ge_of_tendsto' hl fun n ↦ (level_pos z n).le
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr hl
  have h2 : Tendsto (fun n ↦ level z (n+1)) atTop (𝓝 (Real.exp (-1/(z+2*b)))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div ((hl.const_mul 2).const_add z)
      (by positivity))
  have e := tendsto_nhds_unique h1 h2
  exact ⟨b, ⟨⟨e ▸ Real.exp_pos _, e⟩, fun c hc ↦ ge_of_tendsto' hl (sol_le_level hz hc)⟩, hl⟩

/-- The gadgets show that nothing better than the largest solution is possible, for every activity. -/
theorem le_of_lowerBound {t c b : ℝ} (ht : 0 < t) (hc : c ∈ lowerBounds (rowValues t))
    (hb : IsGreatest (Sol (1/t)) b) : c ≤ 2*b/(1/t+2*b) := by
  have hz : 0 < 1/t := by positivity
  obtain ⟨b', h', hl⟩ := exists_greatest hz
  obtain rfl := hb.unique h'
  have h0 := hb.1.1
  have h2 := hl.const_mul 2
  refine ge_of_tendsto' (h2.div (h2.const_add (1/t)) (by positivity)) fun n ↦ ?_
  have h := le_limit ht hc (one_div_pos.mpr (level_pos (1/t) n)) (tree_tendsto hz n) (by
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact ⟨q, q, gad_tree hz hq n⟩)
  rwa [div_div_eq_mul_div, div_one] at h

/-! ### The lower bound applies above the threshold -/

/-- `1 / x - 2 exp (-x)` decreases at first. -/
lemma curve_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 85/100) :
    1/y - 2*Real.exp (-y) ≤ 1/x - 2*Real.exp (-x) := by
  have h0 : 0 < y := by linarith
  have e1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y-x)) := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.add_one_le_exp (-(y-x))
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-x)
  have h4 : 2*Real.exp (-x) ≤ 1/(x*y) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2*Real.exp (-x)*(x*y) = Real.exp (-x) * (2*x*y) := by ring
      _ ≤ Real.exp (-x) * Real.exp x := by gcongr; nlinarith
      _ = 1 := h3
  have h5 : 1/x - 1/y = 1/(x*y) * (y-x) := by field_simp
  have h6 : Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-x) * (y-x) := by rw [e1]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hxy)]

/-- The threshold with its scalar description. -/
theorem threshold : ∃ s : ℝ, 1322325/1000000 ≤ s ∧ s ≤ 1322326/1000000 ∧
    rate s = Real.log (1+s) ∧ (∀ r, 0 < r → (rate r ≤ Real.log (1+r) ↔ r ≤ s)) ∧
      ∀ t, 0 < t → (Neutral.Below t ↔ t ≤ s*(1+s)) := by
  obtain ⟨s, hs, h⟩ := NTUpper.infinite_threshold
  have h2 (r : ℝ) (hr : 0 < r) : rate r ≤ Real.log (1+r) ↔ r ≤ s := (h r hr).2
  refine ⟨s, ?_, ?_, (h s hs).1.mpr rfl, h2, fun t ht ↦ ?_⟩
  · exact (h2 _ (by norm_num)).mp ((below_param (by norm_num)).mp below_lower)
  · have := mt (fun k ↦ (below_param (by norm_num)).mpr ((h2 _ (by norm_num)).mpr k)) not_below_upper
    exact (not_le.mp this).le
  · obtain ⟨hp, h1, -, -⟩ := par_spec ht
    rw [below_iff ht, h2 _ hp]
    constructor <;> intro hle
    · nlinarith
    · by_contra hn
      push Not at hn
      nlinarith

theorem low_of_sol {s : ℝ} (h1 : 1322325/1000000 ≤ s) (h2 : s ≤ 1322326/1000000)
    (heq : rate s = Real.log (1+s)) (hiff : ∀ r, 0 < r → (rate r ≤ Real.log (1+r) ↔ r ≤ s))
    {t b : ℝ} (ht : s*(1+s) < t) (hb : b ∈ Sol (1/t)) : Low (1/t) b := by
  have hs : 0 < s := by linarith
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hz : 0 < 1/t := by positivity
  have hb0 := hb.1
  have hb1 := sol_lt_one hz hb
  set z := 1/t with hzdef
  have hzb : 0 < z+2*b := by positivity
  have hlog : -Real.log b = 1/(z+2*b) := by
    conv_lhs => rw [hb.2]
    rw [Real.log_exp]; ring
  have hbs : b < 1/(1+s) := by
    by_contra hn
    push Not at hn
    -- the solution would belong to a smaller activity
    have hls : Real.log (1/(1+s)) = -rate s := by rw [one_div, Real.log_inv, heq]
    have hx : 1/(z+2*b) ≤ rate s := by
      have := Real.log_le_log (by positivity) hn
      linarith
    have hr : rate s ≤ 85/100 := by
      unfold rate
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h := curve_anti (one_div_pos.mpr hzb) hx hr
    have e1 : Real.exp (-(1/(z+2*b))) = b := by rw [← hlog, neg_neg, Real.exp_log hb0]
    have e2 : Real.exp (-rate s) = 1/(1+s) := by
      rw [heq, Real.exp_neg, Real.exp_log (by positivity), one_div]
    rw [e1, e2, one_div_one_div] at h
    have e3 : 1/rate s - 2*(1/(1+s)) = 1/(s*(1+s)) := by
      unfold rate; field_simp; ring
    have h5 : 1/t < 1/(s*(1+s)) := one_div_lt_one_div_of_lt (by positivity) ht
    rw [e3] at h
    linarith
  have hr : s < 1/b - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hb0]
    rw [lt_div_iff₀ (by positivity)] at hbs
    linarith
  have hr0 : 0 < 1/b - 1 := hs.trans hr
  have key := not_le.mp (mt (hiff _ hr0).mp (not_le.mpr hr))
  refine ⟨hz, hb0, ?_, ?_, ?_⟩
  · refine hbs.le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [show 1 + (1/b-1) = b⁻¹ by rw [one_div]; ring, Real.log_inv, hlog] at key
    have e : rate (1/b-1) = (1-b)/(b*(2-b)) := by
      have : 2 - b ≠ 0 := by linarith
      have h3 : 1 + 2*(1/b-1) = (2-b)/b := by field_simp; ring
      unfold rate
      rw [h3]
      field_simp
      ring
    rw [e, div_lt_div_iff₀ hzb (by nlinarith)] at key
    nlinarith
  · conv_lhs => rw [hb.2, ← hb.2]
    have : b = Real.exp (-(1/(z+2*b))) := by rw [← neg_div]; exact hb.2
    calc b * Real.exp (1/(z+2*b)) = Real.exp (-(1/(z+2*b))) * Real.exp (1/(z+2*b)) := by rw [← this]
      _ = 1 := by rw [← Real.exp_add]; simp

/-! ### The exact value -/

/-- **The worst row, for every activity.** Up to `τ` the infimum is `1 - 1 / √(1 + 4t)`, the value of long
rings. Above `τ` it is `2 b / (1 / t + 2 b)`, where `b` is the largest solution of
`b = exp (-1 / (1 / t + 2 b))`. No row of a finite system attains it. -/
theorem worst_row : ∃ τ : ℝ, 3.070868 < τ ∧ τ < 3.070873 ∧
    (∀ t, 0 < t → t ≤ τ → IsGLB (rowValues t) (1 - 1/√(1+4*t)) ∧
      ∀ p ∈ rowValues t, 1 - 1/√(1+4*t) < p) ∧
    ∀ t, τ < t → ∃ b, IsGreatest {b | 0 < b ∧ b = Real.exp (-1/(1/t+2*b))} b ∧
      IsGLB (rowValues t) (2*b/(1/t+2*b)) ∧ ∀ p ∈ rowValues t, 2*b/(1/t+2*b) < p := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := threshold
  refine ⟨s*(1+s), by norm_num; nlinarith, by norm_num; nlinarith, fun t ht hle ↦ ?_, fun t hlt ↦ ?_⟩
  · have hlow : ∀ p ∈ rowValues t, 1 - 1/√(1+4*t) < p := by
      rintro p ⟨R, L, _, _, G, m, i, hG, rfl⟩
      exact occupancy_gt hG ht ((h5 t ht).mpr hle) i
    refine ⟨⟨fun p hp ↦ (hlow p hp).le, fun c hc ↦ ?_⟩, hlow⟩
    obtain ⟨hp, e1, e2, -⟩ := par_spec ht
    have hl := iter_tendsto hp
    rw [e1] at hl
    refine (le_limit ht hc (by linarith) hl (.of_forall fun n ↦
      ⟨1, 1, gad_iter (by positivity) le_rfl n⟩)).trans_eq ?_
    rw [← e2]
    conv_lhs => rw [show 1/t = 1/(par t * (1+par t)) by rw [e1]]
    field_simp
    ring
  · have ht : 0 < t := lt_trans (by nlinarith) hlt
    obtain ⟨b, hb, -⟩ := exists_greatest (one_div_pos.mpr ht)
    have hL := low_of_sol h1 h2 h3 h4 hlt hb.1
    have hlow : ∀ p ∈ rowValues t, 2*b/(1/t+2*b) < p := by
      rintro p ⟨R, L, _, _, G, m, i, hG, rfl⟩
      exact lt_occupancy ht hL hG i
    exact ⟨b, hb, ⟨fun p hp ↦ (hlow p hp).le, fun c hc ↦ le_of_lowerBound ht hc hb⟩, hlow⟩

end Worst
