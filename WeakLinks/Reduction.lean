module

public import WeakLinks.GoodDraws
import WeakLinks.Clean.Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From good draws to independent transversals

Good draws form a clean sample. The lower bound for clean samples and the upper bound for the
average weight together bound the number of independent transversals from below.
-/

public noncomputable section

namespace WeakLinks

open Finset hiding expect
open Real ProductLaw
open scoped Classical

variable {R B : Type} [Fintype R] {d m k : ℕ} {G : SimpleGraph (R × Fin (2 * d))}
  {b : R → B} {F δ η η' e U : ℝ} {ν f : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

/-! ## The value of a choice -/

theorem abs_logWeight_le (he : 0 < e) (he1 : e ≤ 1) (hF : 1 ≤ F)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (β : B) (y : {r // b r = β} → Fin (2 * d)) :
    |logWeight ν e β y| ≤ log F - log e := by
  have h1 := log_le_log he (le_max_right ((2 * d) ^ Fintype.card {r // b r = β} * ν β y) e)
  have h2 := log_le_log (he.trans_le (le_max_right _ _))
    (max_le ((hν β).density y) (he1.trans hF))
  rw [logWeight, abs_neg]
  exact abs_le.mpr ⟨by linarith [log_nonneg hF], by linarith [log_nonpos he.le he1]⟩

theorem choiceLoad_nonneg (β : B) (y : {r // b r = β} → Fin (2 * d)) : 0 ≤ choiceLoad G b β y :=
  sum_nonneg fun _ _ ↦ theta_nonneg _

theorem choiceLoad_le (hd : 0 < d) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (β : B) (y : {r // b r = β} → Fin (2 * d)) :
    choiceLoad G b β y ≤ k := by
  refine (sum_le_card_nsmul _ _ 1 fun r _ ↦ theta_le_one hd hdeg _).trans ?_
  rw [card_univ, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (hcard β)

/-- The function of a choice whose averages we need. -/
def value (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
    (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ) (e : ℝ) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : ℝ :=
  logWeight ν e β y - (1 - log 2) * choiceLoad G b β y

theorem abs_value_le (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1) (hF : 1 ≤ F)
    (hdeg : ∀ v, degree G v ≤ d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (β : B) (y : {r // b r = β} → Fin (2 * d)) :
    |value G b ν e β y| ≤ log F - log e + k + 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_logWeight_le he he1 hF hν β y)
  have h3 := choiceLoad_nonneg (G := G) β y
  have h4 := choiceLoad_le hd hdeg hcard β y
  have h5 : 0 ≤ log 2 := log_nonneg one_le_two
  have h6 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have h7 : (1 - log 2) * choiceLoad G b β y ≤ 1 * k :=
    mul_le_mul (by linarith) h4 h3 zero_le_one
  have h8 : 0 ≤ (1 - log 2) * choiceLoad G b β y := mul_nonneg (by linarith) h3
  unfold value
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The entropy of a law and the average of the cut off logarithm of the density. -/
theorem entropy_sub_le (hd : 0 < d) (he : 0 < e) (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (β : B) :
    ∑ y, negMulLog (ν β y) - Fintype.card {r // b r = β} * log (2 * d) - e ≤
      ∑ y, ν β y * logWeight ν e β y := by
  set N : ℝ := (2 * d) ^ Fintype.card {r // b r = β} with hN
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN0 : 0 < N := by positivity
  have h1 : ∀ y, negMulLog (ν β y) - ν β y * log N - e / N ≤ ν β y * logWeight ν e β y := by
    intro y
    rcases ((hν β).nonneg y).eq_or_lt with h0 | h0
    · rw [← h0, negMulLog_zero, zero_mul, zero_mul]
      linarith [div_pos he hN0]
    have h2 : 0 < N * ν β y := mul_pos hN0 h0
    have h3 : log (max (N * ν β y) e) ≤ log (N * ν β y) + e / (N * ν β y) := by
      rcases le_total e (N * ν β y) with h | h
      · rw [max_eq_left h]
        linarith [div_pos he h2]
      · rw [max_eq_right h]
        have h4 := log_le_sub_one_of_pos (div_pos he h2)
        rw [log_div he.ne' h2.ne'] at h4
        linarith
    rw [log_mul hN0.ne' h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 h0.le
    have h5 : ν β y * (e / (N * ν β y)) = e / N := by field_simp
    rw [logWeight, negMulLog, ← hN]
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun y _ ↦ h1 y)
  have h2 : (Fintype.card ({r // b r = β} → Fin (2 * d)) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_fin, hN]
    push_cast
    rfl
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, (hν β).sum_eq, sum_const, card_univ,
    nsmul_eq_mul, h2, mul_div_cancel₀ _ hN0.ne', hN, log_pow, one_mul]

theorem sum_mul_choiceLoad (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (β : B) :
    ∑ y, ν β y * choiceLoad G b β y =
      ∑ r : {r // b r = β}, ∑ v, 1 / (2 * d) * (outside G b (r.1, v) / d : ℝ) := by
  simp only [choiceLoad, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ sum_mul_apply (hν β) r fun v ↦ theta G b (r.1, v)

/-! ## Good draws form a clean sample -/

theorem Sample.mem_zone {V : Type} [Fintype B] [Fintype V] {X : Sample B V m} {z : V} {β : B} :
    β ∈ X.zone z ↔ β = (X.home z).1 ∨ ∃ y p, y ≠ z ∧ (X.home y).1 = (X.home z).1 ∧
      X.graph.Adj y p ∧ (X.home p).1 = β := by
  unfold zone
  exact mem_filter.trans (and_iff_right (mem_univ β))

theorem sum_points_eq (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) (β : B) (t : Fin m)
    (g : R × Fin (2 * d) → ℝ) :
    ∑ p ∈ (drawn G b ν e x).points (β, t), g (label b x p) =
      ∑ r : {r // b r = β}, g (r.1, x (β, t) r) := by
  refine Eq.symm (sum_bij (fun r _ ↦ (r.1, t))
    (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, Prod.ext r.2 rfl⟩)
    (fun r _ r' _ h ↦ Subtype.ext (congrArg Prod.fst h)) (fun p hp ↦ ?_) fun r _ ↦ ?_)
  · have h1 := (mem_filter.mp hp).2
    exact ⟨⟨p.1, congrArg Prod.fst h1⟩, mem_univ _, Prod.ext rfl (congrArg Prod.snd h1).symm⟩
  · rw [label_eq x t r.2]

theorem GoodDraws.clean [Fintype B] (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1) (hF : 1 ≤ F)
    (hdeg : ∀ v, degree G v ≤ d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (hη : η ≤ η')
    {x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)} (hx : GoodDraws G b ν f η univ x) :
    (drawn G b ν e x).Clean k (log F - log e) η' := by
  have walks : ¬HasBadWalk (sampleGraph G b x) (fun p ↦ b p.1) fun _ ↦ True := fun h ↦ by
    obtain ⟨n, hn, a, c, -, hw⟩ := h
    exact hx.walks ⟨n, hn, a, c, fun j ↦ ⟨mem_univ _, mem_univ _⟩, hw⟩
  have apart : ∀ p q, (sampleGraph G b x).Adj p q → b p.1 ≠ b q.1 := fun p q h ↦ h.1
  refine ⟨fun c ↦ ?_, fun c ↦ abs_logWeight_le he he1 hF hν c.1 (x c), fun p ↦ theta_nonneg _,
    fun p ↦ theta_le_one hd hdeg _, apart, fun p ↦ ?_,
    fun p q p' q' h h' h1 h2 ↦ single_of_not_hasBadWalk walks apart h h' h1 h2,
    fun p z z' h h' hne ↦ disjoint_left.mpr fun γ h1 h2 ↦
      disjoint_of_not_hasBadWalk walks apart h h' hne
        (Sample.mem_zone.mp h1) (Sample.mem_zone.mp h2)⟩
  · have h1 : (drawn G b ν e x).points c ⊆
        univ.image fun r : {r // b r = c.1} ↦ (r.1, c.2) := fun p hp ↦ by
      have h2 := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨⟨p.1, congrArg Prod.fst h2⟩, mem_univ _,
        Prod.ext rfl (congrArg Prod.snd h2).symm⟩
    exact (card_le_card h1).trans (card_image_le.trans (card_univ.trans_le (hcard c.1)))
  · have h1 := hx.degree_le p (mem_univ _)
    rw [← Nat.cast_sum, ← card_adj_eq] at h1
    refine h1.trans ?_
    change (theta G b (label b x p) + η) * m / 2 ≤ (theta G b (label b x p) + η') * m / 2
    gcongr

/-! ## The constants -/

theorem half_le_one_sub_exp {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : τ / 2 ≤ 1 - exp (-τ) := by
  have h2 : exp (-τ) ≤ (τ + 1)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by linarith) (add_one_le_exp τ)
  have h3 : (τ + 1)⁻¹ ≤ 1 - τ / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- First the number `m` of draws is large, then `δ` is small. -/
theorem exists_draws (k : ℕ) {F η V ε : ℝ} (hF : 1 ≤ F) (hη : 0 < η) (hV : 0 < V) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (m₀ : ℕ) : ∃ m, m₀ ≤ m ∧ 0 < m ∧ ∃ l, 0 ≤ l ∧ ∃ δ, 0 < δ ∧
      exp (ε / m + l * k) ≤ 1 + η / 2 ∧
      exp (ε / m) * (k ^ 2 * (F * δ)) + (walkConst k F * exp (8 * (ε / m)) * m ^ 8 * δ +
        (k * (exp (ε / m) * exp (-(l * η * m / 4))) +
        (exp (ε / m * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (m * k) +
        exp (ε / m * m) * exp (-(η ^ 2 * m / (8 * V ^ 2)))))) ≤ 1 - exp (-(ε / m)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL : 0 < log (1 + η / 2) := log_pos (by linarith)
  set l := log (1 + η / 2) / (2 * (k + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hlk : l * k ≤ log (1 + η / 2) / 2 := by
    rw [hl, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  set c := min (l * η / 4) (η ^ 2 / (8 * V ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  set D := k * exp 1 + exp 2 * exp (l * k) * k + exp 1 with hD
  have hD0 : 0 ≤ D := by positivity
  -- The number of draws.
  have t1 : Filter.Tendsto (fun x : ℝ ↦ D / c ^ 2 * ((c * x) ^ 2 * exp (-(c * x)))) Filter.atTop
      (nhds (D / c ^ 2 * 0)) :=
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.tendsto_id.const_mul_atTop hc0)).const_mul _
  rw [mul_zero] at t1
  have t2 : Filter.Tendsto (fun x : ℝ ↦ ε / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((((t1.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (by positivity : 0 < ε / 4)).and ((t2.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (by positivity : 0 < log (1 + η / 2) / 2))).and
    (Filter.eventually_ge_atTop (max 1 m₀))).exists
  have hm : 0 < m := (le_max_left _ _).trans h3
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm0 : (0 : ℝ) < m := by linarith
  simp only [Function.comp_apply] at h1 h2
  have hτ1 : ε / m ≤ 1 := (div_le_one₀ hm0).mpr (hε1.trans hm1)
  have hτ0 : 0 < ε / m := by positivity
  have hW := walkConst_nonneg k hF
  set A := exp 1 * (k ^ 2 * F) + walkConst k F * exp 8 * m ^ 8 + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨m, (le_max_right _ _).trans h3, hm, l, hl0.le, ε / m / 4 / A, by positivity, ?_, ?_⟩
  · rw [← le_log_iff_exp_le (by positivity)]
    linarith
  set δ := ε / m / 4 / A with hδ
  have hδ0 : 0 < δ := by positivity
  set X := exp (-(c * m)) with hX
  have e1 : exp (-(l * η * m / 4)) ≤ X := exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_left (l * η / 4) (η ^ 2 / (8 * V ^ 2))) hm0.le
    rw [← hc] at this
    linarith)
  have e2 : exp (-(η ^ 2 * m / (8 * V ^ 2))) ≤ X := exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_right (l * η / 4) (η ^ 2 / (8 * V ^ 2))) hm0.le
    rw [← hc, div_mul_eq_mul_div] at this
    linarith)
  have b1 : exp (ε / m) ≤ exp 1 := exp_le_exp.mpr hτ1
  have b2 : exp (8 * (ε / m)) ≤ exp 8 := exp_le_exp.mpr (by linarith)
  have b3 : exp (ε / m * 2) ≤ exp 2 := exp_le_exp.mpr (by linarith)
  have b4 : exp (ε / m * m) ≤ exp 1 := exp_le_exp.mpr (by rwa [div_mul_cancel₀ _ hm0.ne'])
  have s1 : exp (ε / m) * (k ^ 2 * (F * δ)) + walkConst k F * exp (8 * (ε / m)) * m ^ 8 * δ ≤
      ε / m / 4 := by
    calc _ ≤ exp 1 * (k ^ 2 * (F * δ)) + walkConst k F * exp 8 * m ^ 8 * δ := by gcongr
      _ ≤ A * δ := by rw [hA]; linarith
      _ = ε / m / 4 := mul_div_cancel₀ _ hA0.ne'
  have s2 : k * (exp (ε / m) * exp (-(l * η * m / 4))) +
      (exp (ε / m * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (m * k) +
        exp (ε / m * m) * exp (-(η ^ 2 * m / (8 * V ^ 2)))) ≤ ε / m / 4 := by
    calc _ ≤ k * (exp 1 * X) + (exp 2 * exp (l * k) * X * (m * k) + exp 1 * X) := by gcongr
      _ ≤ k * (exp 1 * X) * m + (exp 2 * exp (l * k) * X * (m * k) + exp 1 * X * m) := by
          have h4 : k * (exp 1 * X) ≤ k * (exp 1 * X) * m :=
            le_mul_of_one_le_right (by positivity) hm1
          have h5 : exp 1 * X ≤ exp 1 * X * m := le_mul_of_one_le_right (by positivity) hm1
          linarith
      _ = D / c ^ 2 * ((c * m) ^ 2 * exp (-(c * m))) / m := by
          rw [hD, hX]
          field_simp
          ring
      _ ≤ ε / 4 / m := by gcongr
      _ = ε / m / 4 := by ring
  have s3 := half_le_one_sub_exp hτ0.le hτ1
  linarith

/-! ## The bound with an error for every block -/

theorem exp_le_count [Fintype B] {ε₀ ε₁ : ℝ} (hd : 0 < d) (hm : 0 < m) (he : 0 < e) (he1 : e ≤ 1)
    (hF : 1 ≤ F) (hdeg : ∀ v, degree G v ≤ d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (hη : η ≤ η')
    (clean : ∀ X : Sample B (R × Fin m) m, X.Clean k (log F - log e) η' →
      exp (∑ β, (Sample.mean X.u β - (1 - log 2) * Sample.mean X.load β - ε₁)) ≤
        X.weight univ fun _ ↦ 1)
    (good : exp (-(ε₀ * Fintype.card B)) ≤ prob (fun c : B × Fin m ↦ ν c.1)
      (GoodDraws G b ν (value G b ν e) η univ)) :
    exp (∑ β, ∑ y, negMulLog (ν β y)
        - (1 - log 2) * ∑ r, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ)
        - (e + η + ε₁ + ε₀) * Fintype.card B) ≤ count G := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw := isLaws (m := m) hν
  set w : ∀ c : B × Fin m, ({r // b r = c.1} → Fin (2 * d)) → ℝ := fun c ↦ ν c.1 with hwdef
  set A : ℝ := ∑ β, (∑ y, ν β y * value G b ν e β y - η - ε₁) with hA
  have point : ∀ x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d),
      exp A * (if GoodDraws G b ν (value G b ν e) η univ x then (1 : ℝ) else 0) ≤
        if ∀ c, Proper G b c.1 (x c) then (drawn G b ν e x).weight univ fun _ ↦ 1 else 0 := by
    intro x
    by_cases hx : GoodDraws G b ν (value G b ν e) η univ x
    swap
    · rw [ite_eq_right hx, mul_zero]
      split_ifs
      · refine expect_nonneg (isLaws_uniform hm) fun s ↦ ?_
        split_ifs
        exacts [(exp_pos _).le, le_rfl]
      · exact le_rfl
    rw [ite_eq_left hx, ite_eq_left fun c ↦ hx.proper c (mem_univ c), mul_one]
    refine le_trans (exp_le_exp.mpr (sum_le_sum fun β _ ↦ ?_))
      (clean _ (hx.clean hd he he1 hF hdeg hcard hν hη))
    have h1 := hx.mean_ge β fun t ↦ mem_univ _
    have h2 : ∀ t, value G b ν e β (x (β, t)) = (drawn G b ν e x).u (β, t) -
        (1 - log 2) * (drawn G b ν e x).load (β, t) := fun t ↦ by
      rw [value, choiceLoad, ← sum_points_eq (G := G) (ν := ν) (e := e) x β t (theta G b)]
      rfl
    simp only [h2, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc] at h1
    change _ ≤ Sample.mean _ β - (1 - log 2) * Sample.mean _ β at h1
    linarith
  have h1 : exp A * exp (-(ε₀ * Fintype.card B)) ≤ count G / (2 * d) ^ Fintype.card R := by
    refine (mul_le_mul_of_nonneg_left good (exp_pos A).le).trans ?_
    unfold prob
    rw [← expect_const_mul]
    exact (expect_mono hw point).trans (expect_weight_le hd hm he hν)
  rw [le_div_iff₀ (by positivity), ← exp_add] at h1
  refine le_trans ?_ h1
  rw [← exp_log (by positivity : (0 : ℝ) < (2 * d) ^ Fintype.card R), ← exp_add, log_pow]
  refine exp_le_exp.mpr ?_
  have h2 : ∀ β, ∑ y, negMulLog (ν β y) - Fintype.card {r // b r = β} * log (2 * d) - e -
      (1 - log 2) * ∑ r : {r // b r = β}, ∑ v, 1 / (2 * d) * (outside G b (r.1, v) / d : ℝ) ≤
        ∑ y, ν β y * value G b ν e β y := fun β ↦ by
    have h3 : ∑ y, ν β y * value G b ν e β y =
        ∑ y, ν β y * logWeight ν e β y - (1 - log 2) * ∑ y, ν β y * choiceLoad G b β y := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [value]; ring
    rw [h3, sum_mul_choiceLoad hν]
    linarith [entropy_sub_le hd he hν β]
  have h3 := sum_le_sum fun β (_ : β ∈ univ) ↦ h2 β
  have h4 : ∑ β, (Fintype.card {r // b r = β} : ℝ) = Fintype.card R := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv b)]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, h4, ← mul_sum,
    Fintype.sum_fiberwise b fun r ↦ ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ), sum_const,
    card_univ, nsmul_eq_mul] at h3
  rw [hA, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul]
  linarith

theorem exists_exp_le_count (k : ℕ) {F ε : ℝ} (hF : 1 ≤ F) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R B : Type) [Fintype R] [Fintype B] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
      (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ), 0 < d → (∀ v, degree G v ≤ d) →
      (∀ β, Fintype.card {r // b r = β} ≤ k) → (∀ r s, b r ≠ b s → Light G (δ * d) r s) →
      (∀ β, IsBlockLaw G b F (δ * d) β (ν β)) →
      exp (∑ β, ∑ y, negMulLog (ν β y)
        - (1 - log 2) * ∑ r, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ)
        - ε * Fintype.card B) ≤ count G := by
  set e := min 1 (ε / 4) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ ε / 4 := min_le_right _ _
  have hU : 0 ≤ log F - log e := by linarith [log_nonneg hF, log_nonpos he0.le he1]
  obtain ⟨η', hη', m₀, clean⟩ :=
    Sample.exists_exp_le_weight k hU (by positivity : 0 < ε / 4)
  set η := min η' (ε / 4) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨m, hm₀, hm, l, hl, δ, hδ, hlk, hsum⟩ :=
    exists_draws k (V := log F - log e + k + 1) hF hη0 (by positivity) he0 he1 m₀
  refine ⟨δ, hδ, fun R B _ _ d G b ν hd hdeg hcard hlight hν ↦ ?_⟩
  have hτ : 0 ≤ e / m := by positivity
  have good := exp_neg_le_prob (isLaws (m := m) hν)
    (hereditary_goodDraws (G := G) (f := value G b ν e) hm) hτ
    (budget_goodDraws hd hm hF hδ.le hτ hdeg hcard hlight hν hl hη0.le hlk (by positivity)
      (abs_value_le hd he0 he1 hF hdeg hcard hν) hsum)
  have h1 : e / m * Fintype.card (B × Fin m) = e * Fintype.card B := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  rw [h1] at good
  refine le_trans (exp_le_exp.mpr ?_) (exp_le_count (ε₁ := ε / 4) hd hm he0 he1 hF hdeg hcard hν
    (min_le_left _ _) (fun X hX ↦ clean m hm₀ B (R × Fin m) X hX) good)
  have h2 : (e + η + ε / 4 + e) * Fintype.card B ≤ ε * Fintype.card B :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right η' (ε / 4)]) (Nat.cast_nonneg _)
  linarith

end WeakLinks
