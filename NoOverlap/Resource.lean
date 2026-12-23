module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One resource

A resource has slots in several rows, and at most one of its slots may be chosen. If `p i` is half
the mass of its slot in row `i`, the resource contributes at least `exp (gain S p)` to the count
(`LowerBound`). Here `gain` is bounded from below, by the number of slots.
-/

noncomputable section
open Classical Finset Real
namespace NoOverlap

/-- The cost `-(1 - u) log (1 - u)`. -/
def cost (u : ℝ) : ℝ := negMulLog (1 - u)

theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem cost_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : cost u ≤ u - u ^ 2 / 2 := by
  have hd : ∀ v : ℝ, 0 < v →
      HasDerivAt (fun v : ℝ => (1 - v ^ 2) / 2 + v * log v) (-v + (log v + 1)) v := by
    intro v hv
    have e1 := ((hasDerivAt_pow 2 v).const_sub 1).div_const 2
    convert e1.add (hasDerivAt_mul_log hv.ne') using 1
    push_cast
    ring
  have anti : AntitoneOn (fun v : ℝ => (1 - v ^ 2) / 2 + v * log v) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((by fun_prop : Continuous fun v : ℝ => (1 - v ^ 2) / 2).add
        continuous_mul_log).continuousOn
    · intro v hv
      rw [interior_Icc] at hv
      exact (hd v hv.1).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hd v hv.1).deriv]
      linarith [log_le_sub_one_of_pos hv.1]
  have h := anti (a := 1 - u) (b := 1) ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
    (by linarith)
  simp only [log_one, mul_zero] at h
  simp only [cost, negMulLog]
  nlinarith

/-- `log` lies above its chords from `1`. -/
theorem chord {c t : ℝ} (hc : 0 < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * log c ≤ log (1 - t + t * c) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hc)
    (sub_nonneg.mpr h1) h0 (by ring)
  simpa using h

/-- `negMulLog` lies above its chords. -/
theorem mean_le {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * negMulLog x + b * negMulLog y ≤ negMulLog (a * x + b * y) :=
  concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) ha hb hab

theorem log_two_bounds : 0.6931 < log 2 ∧ log 2 < 0.69315 :=
  ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

theorem half_le_log : 1 / 2 ≤ 3 * log 3 - 4 * log 2 := by
  have h : 3 * log 3 - 4 * log 2 = log (27 / 16) := by
    rw [log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, log_pow]
    norm_num
  rw [h, le_log_iff_exp_le (by norm_num)]
  have h1 : exp (1 / 2) ^ 2 = exp 1 := by
    rw [← exp_natCast_mul]
    norm_num
  have := exp_one_lt_d9
  exact le_of_sq_le_sq (by rw [h1]; norm_num at *; linarith) (by norm_num)

/-- **Two slots.** -/
theorem two_slots {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    0 ≤ (a + b) * log 2 - (cost a + cost b) + cost (a + b) ∧
      (1 / 2 ≤ a + b →
        (1 - (a + b)) / 2 ≤ (a + b) * log 2 - (cost a + cost b) + cost (a + b)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - (a + b) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ 1 := by linarith
  have l2 := log_two_bounds
  have jensen : cost a + cost b ≤ (1 + t) * log 2 - (1 + t) * log (1 + t) := by
    have h1 := mean_le (x := 1 - a) (y := 1 - b) (a := 1 / 2) (b := 1 / 2) (by linarith)
      (by linarith) (by norm_num) (by norm_num) (by norm_num)
    rw [show 1 / 2 * (1 - a) + 1 / 2 * (1 - b) = (1 + t) / 2 by linarith] at h1
    have h3 : negMulLog ((1 + t) / 2) = -((1 + t) / 2) * (log (1 + t) - log 2) := by
      rw [negMulLog, log_div (by linarith) (by norm_num)]
    rw [h3] at h1
    simp only [cost]
    linarith
  have e : cost (a + b) = -t * log t := by rw [cost, ← ht, negMulLog]
  have e' : a + b = 1 - t := by linarith
  rw [e, e']
  rcases t0.eq_or_lt with h0 | h0
  · rw [← h0] at jensen ⊢
    simp only [add_zero, log_one, mul_zero] at jensen
    constructor
    · linarith
    · intro _
      linarith
  have ratio : log (1 + t) - log t = log ((1 + t) / t) := (log_div (by linarith) h0.ne').symm
  constructor
  · have h1 := chord (c := 2) (by norm_num) t0 t1
    rw [show 1 - t + t * 2 = 1 + t by ring] at h1
    have h2 : log 2 ≤ log (1 + t) - log t := by
      rw [ratio]
      exact log_le_log (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 t0]
  · intro hs
    have h1 := chord (c := 3 / 2) (t := 2 * t) (by norm_num) (by linarith) (by linarith)
    rw [show 1 - 2 * t + 2 * t * (3 / 2) = 1 + t by ring, log_div (by norm_num) (by norm_num)] at h1
    have h2 : log 3 ≤ log (1 + t) - log t := by
      rw [ratio]
      exact log_le_log (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 t0, mul_le_mul_of_nonneg_left half_le_log t0]

variable {ι : Type*} {S : Finset ι} {p : ι → ℝ}

/-- The logarithm of the factor that a resource contributes to the count. -/
def gain (S : Finset ι) (p : ι → ℝ) : ℝ :=
  (∑ i ∈ S, p i) * log 2 - ∑ i ∈ S, cost (p i) + cost (∑ i ∈ S, p i)

theorem gain_filter (h0 : ∀ i ∈ S, 0 ≤ p i) : gain (S.filter fun i => 0 < p i) p = gain S p := by
  have h : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i ∈ S.filter (fun i => 0 < p i), f (p i) = ∑ i ∈ S, f (p i) := by
    intro f hf
    refine sum_filter_of_ne fun i hi hne => (h0 i hi).lt_of_ne ?_
    intro h
    exact hne (by rw [← h, hf])
  unfold gain
  rw [h cost cost_zero, h (fun u => u) rfl]

/-- **At least three slots.** -/
theorem three_slots (h0 : ∀ i ∈ S, 0 ≤ p i) (h : ∀ i ∈ S, 0 < p i → ∑ k ∈ S, p k ≤ 1 / 2 + p i)
    (h3 : 2 < (S.filter fun i => 0 < p i).card) : 0.28 * ∑ i ∈ S, p i ≤ gain S p := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h3
  rw [mem_filter] at ha hb hc
  have l2 := log_two_bounds
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ S, p i := ⟨_, rfl⟩
  have three : p a + (p b + p c) ≤ s := by
    have h1 : ({a, b, c} : Finset ι) ⊆ S := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [ha.1, hb.1, hc.1]
    have h2 := sum_le_sum_of_subset_of_nonneg h1 fun i hi _ => h0 i hi
    rwa [sum_insert (by simp [hab, hac]), sum_pair hbc, ← hs] at h2
  have s1 : s ≤ 3 / 4 := by
    have := h a ha.1 ha.2; have := h b hb.1 hb.2; have := h c hc.1 hc.2
    linarith
  have s0 : 0 < s := by linarith [ha.2, hb.2, hc.2]
  have le_s : ∀ i ∈ S, p i ≤ s := fun i hi => hs ▸ single_le_sum h0 hi
  unfold gain
  rw [← hs]
  rcases le_total s (1 / 2) with hs2 | hs2
  · have h1 : ∑ i ∈ S, cost (p i) ≤ s := by
      rw [hs]
      refine sum_le_sum fun i hi => (cost_le (h0 i hi) (by linarith [le_s i hi])).trans ?_
      nlinarith [sq_nonneg (p i)]
    have h2 : s * log 2 ≤ cost s := by
      have := mean_le (x := 1) (y := 1 / 2) (a := 1 - 2 * s) (b := 2 * s) (by norm_num)
        (by norm_num) (by linarith) (by linarith) (by ring)
      rw [show (1 - 2 * s) * 1 + 2 * s * (1 / 2) = 1 - s by ring] at this
      simp only [negMulLog, log_one, one_div, log_inv] at this
      simp only [cost, negMulLog]
      linarith
    nlinarith
  · have h1 : ∑ i ∈ S, cost (p i) ≤ s - s * (s - 1 / 2) / 2 := by
      have h2 : ∀ i ∈ S, cost (p i) ≤ p i - p i * ((s - 1 / 2) / 2) := by
        intro i hi
        refine (cost_le (h0 i hi) (by linarith [le_s i hi])).trans ?_
        rcases (h0 i hi).eq_or_lt with h' | h'
        · simp [← h']
        · have := h i hi h'
          rw [← hs] at this
          nlinarith
      refine (sum_le_sum h2).trans_eq ?_
      rw [sum_sub_distrib, ← sum_mul, ← hs]
      ring
    have h2 : log 2 / 2 ≤ cost s := by
      have := mean_le (x := 1 / 2) (y := 1 / 4) (a := 3 - 4 * s) (b := 4 * s - 2) (by norm_num)
        (by norm_num) (by linarith) (by linarith) (by ring)
      rw [show (3 - 4 * s) * (1 / 2) + (4 * s - 2) * (1 / 4) = 1 - s by ring] at this
      have l4 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num
      simp only [negMulLog, one_div, log_inv, l4] at this
      simp only [cost, negMulLog]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr s1)
      (by linarith : (0 : ℝ) ≤ 1.53 - log 2 - (s + 3 / 4) / 2)]

/-- **Any number of slots except two.** -/
theorem gain_ge (h0 : ∀ i ∈ S, 0 ≤ p i) (h : ∀ i ∈ S, 0 < p i → ∑ k ∈ S, p k ≤ 1 / 2 + p i)
    (h2 : (S.filter fun i => 0 < p i).card ≠ 2) : 0.28 * ∑ i ∈ S, p i ≤ gain S p := by
  rcases lt_or_ge 2 (S.filter fun i => 0 < p i).card with h3 | h3
  · exact three_slots h0 h h3
  have hs : ∑ i ∈ S.filter (fun i => 0 < p i), p i = ∑ i ∈ S, p i :=
    sum_filter_of_ne fun i hi hne => (h0 i hi).lt_of_ne' hne
  have e : gain S p = (∑ i ∈ S, p i) * log 2 := by
    rw [← gain_filter h0]
    unfold gain
    rw [hs]
    have h4 : (S.filter fun i => 0 < p i).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h5 | h5
    · rw [← hs, card_eq_zero.mp h5]
      simp [cost_zero]
    · obtain ⟨i, hi⟩ := card_eq_one.mp h5
      rw [← hs, hi]
      simp
  have := sum_nonneg h0
  have := log_two_bounds
  rw [e]
  nlinarith

/-- **Exactly two slots.** -/
theorem gain_two (h0 : ∀ i ∈ S, 0 ≤ p i) {a b : ι} (hab : a ≠ b)
    (h2 : S.filter (fun i => 0 < p i) = {a, b}) (h1 : p a + p b ≤ 1) :
    0 ≤ gain S p ∧ (1 / 2 ≤ p a + p b → (1 - (p a + p b)) / 2 ≤ gain S p) := by
  have ha : a ∈ S ∧ 0 < p a := mem_filter.mp (h2 ▸ mem_insert_self a _)
  have hb : b ∈ S ∧ 0 < p b := mem_filter.mp (h2 ▸ mem_insert_of_mem (mem_singleton_self b))
  rw [← gain_filter h0, h2, gain, sum_pair hab, sum_pair hab]
  exact two_slots ha.2.le hb.2.le h1

end NoOverlap
