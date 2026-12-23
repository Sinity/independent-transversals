module

public import WeakLinks.Clean.Good
public import WeakLinks.Clean.Step
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contribution of one block

A block of colour `j` contributes on average nearly `mean u + mean load * log (level j)` to the
logarithm of the weight.
-/

@[expose] public noncomputable section

open Finset Real ProductLaw
open scoped Classical

namespace WeakLinks.Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} {X : Sample B V m} {k K : ℕ}
  {U η ζ q C : ℝ} {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- The contribution of a block without the error terms. -/
def mainTerm (X : Sample B V m) (η : ℝ) (K j : ℕ) (β : B) : ℝ :=
  mean X.u β + mean X.load β * log (level η K j)

/-- The error in the average of the logarithm of the contribution. -/
def gainError (k K : ℕ) (U η q C : ℝ) : ℝ :=
  η * (8 + 2 * U + 16 * k) + 2 * k / K * (C - log q + (U + 1)) - log (1 - q)

omit [Fintype B] in
theorem abs_mean_le {f : B × Fin m → ℝ} {b : ℝ} (hm : 0 < m) (hf : ∀ c, |f c| ≤ b) (β : B) :
    |mean f β| ≤ b := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [mean, abs_div, Nat.abs_cast, div_le_iff₀ hm']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun t _ ↦ hf _).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

omit [Fintype B] in
theorem mean_mono {f g : B × Fin m → ℝ} (h : ∀ c, f c ≤ g c) (β : B) : mean f β ≤ mean g β :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ h _) (Nat.cast_nonneg m)

variable (X) in
theorem dropped_congr {x y : B → Fin m} {β : B} (h : ∀ γ ∈ X.ball β, x γ = y γ) :
    X.Dropped col j x β ↔ X.Dropped col j y β := by
  unfold Dropped
  rw [h β (X.self_mem_ball β)]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ X.hit_congr fun γ hγ ↦ h γ ?_
  have h1 := X.hitters_subset_ball p hγ
  rwa [show X.home p = (β, y β) from (mem_filter.mp hp).2] at h1

variable (X) in
theorem dependsOn_logGain (β : B) : DependsOn' (X.logGain col j M q C β) (X.ball β) :=
  fun x y h ↦ by
    unfold logGain
    rw [h β (X.self_mem_ball β)]
    exact if_congr (X.dropped_congr h) rfl rfl

section
variable (h : X.Inv col j O M k K η) (hX : X.Clean k U η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18)
include h hX hη hη'

omit [Fintype B] hX hη hη' in
theorem Inv.mass_eq_zero_or_one_le (c : B × Fin m) : X.mass M c = 0 ∨ 1 ≤ X.mass M c := by
  by_cases h1 : ∃ p ∈ X.points c, M p = 0
  · obtain ⟨p, hp, h1⟩ := h1
    exact .inl (prod_eq_zero hp h1)
  · push Not at h1
    refine .inr ?_
    calc (1 : ℝ) = ∏ p ∈ X.points c, 1 := prod_const_one.symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p hp ↦
        (h.zero_or_one_le p).resolve_left (h1 p hp)

omit [Fintype B] hX in
/-- The logarithm of the density of a pick. -/
theorem Inv.neg_log_density_le (hj : j ≤ K) (hm : 0 < m) (c : B × Fin m) :
    -log (X.density M c) ≤ 1 := by
  rcases h.mass_eq_zero_or_one_le c with h1 | h1
  · rw [density, h1, zero_div, log_zero, neg_zero]
    exact zero_le_one
  · have hY := h.mean_pos hη hη' hj hm c.1
    have h2 := (abs_le.mp (h.abs_mean_sub_one_le hη hj hm c.1)).2
    rw [density, log_div (by linarith) hY.ne']
    linarith [log_nonneg h1, log_le_sub_one_of_pos hY]

theorem Inv.density_mul_le (hj : j ≤ K) (hm : 0 < m) (c : B × Fin m) :
    X.density M c * (X.u c + X.load c * log (level η K j) - η * (12 * k + 2)) ≤
      X.density M c * (X.u c - log (X.density M c)) := by
  rcases h.mass_eq_zero_or_one_le c with h1 | h1
  · rw [density, h1, zero_div, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (h.density_nonneg hη hη' hj hm c)
  have hY := h.mean_pos hη hη' hj hm c.1
  have hY1 := (abs_le.mp (h.abs_mean_sub_one_le hη hj hm c.1)).1
  have hl := one_third_le_level hη hη' hj
  have hl0 : 0 < level η K j := by linarith
  have hL : 0 ≤ -log (level η K j) := neg_nonneg.mpr (log_nonpos hl0.le (level_le_one hη))
  have hL2 : -log (level η K j) ≤ 2 := by
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hl0)).trans ?_
    have := inv_anti₀ (by norm_num) hl
    norm_num at this
    linarith
  -- The logarithm of the product of the factors.
  have h2 : log (X.mass M c) ≤ (X.load c + 6 * η * k) * -log (level η K j) := by
    have hne : ∀ p ∈ X.points c, M p ≠ 0 := prod_ne_zero_iff.mp (show X.mass M c ≠ 0 by linarith)
    rw [mass, log_prod hne]
    have h3 : ∀ p ∈ X.points c, log (M p) ≤ (X.θ p + 6 * η) * -log (level η K j) := fun p hp ↦ by
      have h4 := log_le_log ((h.nonneg p).lt_of_ne (hne p hp).symm) (h.le p)
      rw [log_rpow hl0, neg_mul, ← mul_neg] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right
        (div_le_self (by linarith [hX.θ_nonneg p]) (by linarith)) hL)
    refine (sum_le_sum h3).trans ?_
    rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hL
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hX.card_points_le c)) (by positivity)
  -- The logarithm of the average.
  have h5 : -(2 * η) ≤ log (Sample.mean (X.mass M) c.1) := by
    have h6 := one_sub_inv_le_log_of_pos hY
    have h7 : (Sample.mean (X.mass M) c.1)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_le_iff_one_le_mul₀' hY]
      nlinarith
    linarith
  rw [density, log_div (by linarith) hY.ne']
  have h8 : 6 * η * k * -log (level η K j) ≤ 6 * η * k * 2 :=
    mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith

/-- The average of the logarithm of the weight divided by the density. -/
theorem Inv.mainTerm_le (hj : j ≤ K) (hm : 0 < m) (β : B) :
    X.mainTerm η K j β - η * (8 + 2 * U + 16 * k) ≤
      Sample.mean (fun c ↦ X.density M c * (X.u c - log (X.density M c))) β := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl := one_third_le_level hη hη' hj
  have hl0 : 0 < level η K j := by linarith
  set L := log (level η K j) with hLdef
  have hL : L ≤ 0 := log_nonpos hl0.le (level_le_one hη)
  have hL2 : -2 ≤ L := by
    have h1 := one_sub_inv_le_log_of_pos hl0
    have h2 := inv_anti₀ (by norm_num) hl
    norm_num at h2
    linarith
  set Y := Sample.mean (X.mass M) β with hYdef
  have hY : 0 < Y := h.mean_pos hη hη' hj hm β
  obtain ⟨hY1, hY2⟩ := abs_le.mp (h.abs_mean_sub_one_le hη hj hm β)
  have hjK : η * j / K ≤ η := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hη (div_le_one_of_le₀ (Nat.cast_le.mpr hj) (Nat.cast_nonneg K))
  have hu := (abs_le.mp ((h.mean β 1).trans hjK)).1
  have hθ := (abs_le.mp ((h.mean β 2).trans hjK)).2
  change -η ≤ Sample.mean (fun c ↦ X.mass M c * X.u c) β - Sample.mean X.u β at hu
  change Sample.mean (fun c ↦ X.mass M c * X.load c) β - Sample.mean X.load β ≤ η at hθ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hU := hX.U_nonneg (β, ⟨0, hm⟩)
  have h1 : Sample.mean (fun c ↦ X.density M c * (X.u c + X.load c * L - η * (12 * k + 2))) β =
      (Sample.mean (fun c ↦ X.mass M c * X.u c) β +
        Sample.mean (fun c ↦ X.mass M c * X.load c) β * L) / Y -
        η * (12 * k + 2) := by
    have h2 : ∀ t, X.density M (β, t) * (X.u (β, t) + X.load (β, t) * L - η * (12 * k + 2)) =
        (X.mass M (β, t) * X.u (β, t) + X.mass M (β, t) * X.load (β, t) * L) / Y -
          X.mass M (β, t) * (η * (12 * k + 2) / Y) := fun t ↦ by
      rw [density]
      change X.mass M (β, t) / Y * _ = _
      ring
    have h3 : ∑ t, X.mass M (β, t) = Y * m := (div_mul_cancel₀ _ hm'.ne').symm
    simp only [Sample.mean, h2, sum_sub_distrib, ← sum_div, sum_add_distrib, ← sum_mul, h3]
    field_simp
  refine le_trans ?_ (mean_mono (h.density_mul_le hX hη hη' hj hm) β)
  rw [h1]
  have hu1 := abs_le.mp (abs_mean_le hm hX.abs_u_le β)
  have hθ0 := abs_le.mp (abs_mean_le hm
    (fun c ↦ (abs_of_nonneg (hX.load_nonneg c)).trans_le (hX.load_le c)) β)
  have hθ1 : 0 ≤ Sample.mean X.load β :=
    div_nonneg (sum_nonneg fun t _ ↦ hX.load_nonneg _) hm'.le
  set N := X.mainTerm η K j β with hN
  have hN1 : N = Sample.mean X.u β + Sample.mean X.load β * L := rfl
  have hN2 : |N| ≤ U + 2 * k := by
    rw [hN1]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have h4 : N - 2 * η * (3 + U + 2 * k) ≤
      (Sample.mean (fun c ↦ X.mass M c * X.u c) β +
        Sample.mean (fun c ↦ X.mass M c * X.load c) β * L) / Y := by
    rw [le_div_iff₀ hY]
    have h5 : N - 3 * η ≤
        Sample.mean (fun c ↦ X.mass M c * X.u c) β +
          Sample.mean (fun c ↦ X.mass M c * X.load c) β * L := by
      rw [hN1]
      nlinarith
    have h6 : N * (Y - 1) ≤ (U + 2 * k) * η := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hN2 (abs_le.mpr ⟨hY1, hY2⟩) (abs_nonneg _) (by positivity))
    have h7 : 0 ≤ η * (3 + U + 2 * k) := by positivity
    have h8 : 1 / 2 ≤ Y := by linarith
    nlinarith
  linarith

end

section
variable (h : X.Inv col j O M k K η) (hX : X.Clean k U η) (hcol : X.Balanced col K η)
  (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m) (hq : 0 < q) (hq1 : q < 1)
  (hC : 0 ≤ C)
include h hX hη hη' hj hm hq hq1 hC

omit hC in
theorem Inv.log_add_sub_log_le (c : B × Fin m) :
    log (1 - q) + X.u c - log (X.density M c) ≤ U + 1 := by
  linarith [(abs_le.mp (hX.abs_u_le c)).2, h.neg_log_density_le hη hη' hj.le hm c,
    log_nonpos (sub_pos.mpr hq1).le (sub_le_self 1 hq.le)]

theorem Inv.logGain_le (β : B) (x : B → Fin m) : X.logGain col j M q C β x ≤ U + 1 := by
  unfold logGain
  split_ifs
  · linarith [hX.U_nonneg (β, x β), log_nonpos hq.le hq1.le]
  · exact h.log_add_sub_log_le hX hη hη' hj hm hq hq1 _

include hcol

theorem Inv.expect_logGain_ge {β : B} (hβ : col β = j) :
    X.mainTerm η K j β - gainError k K U η q C ≤
      ProductLaw.expect (X.pick col j M) (X.logGain col j M q C β) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hU := hX.U_nonneg (β, ⟨0, hm⟩)
  have hlq := log_nonpos hq.le hq1.le
  set A := C - log q + (U + 1) with hA
  have hA0 : 0 ≤ A := by linarith
  have point : ∀ x, log (1 - q) + ((X.u (β, x β) - log (X.density M (β, x β))) +
      -A * ind (fun x ↦ X.Dropped col j x β) x) ≤ X.logGain col j M q C β x := fun x ↦ by
    have h1 := h.log_add_sub_log_le hX hη hη' hj hm hq hq1 (β, x β)
    unfold logGain ind
    split_ifs <;> linarith
  refine le_trans ?_ (expect_mono hpick point)
  rw [expect_add, expect_const hpick, expect_add, expect_const_mul]
  have h1 : ProductLaw.expect (X.pick col j M)
      (fun x ↦ X.u (β, x β) - log (X.density M (β, x β))) =
      Sample.mean (fun c ↦ X.density M c * (X.u c - log (X.density M c))) β := by
    rw [expect_apply hpick β fun t ↦ X.u (β, t) - log (X.density M (β, t)), Sample.mean, sum_div]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [pick, ite_eq_left hβ]
    ring
  have h2 : ProductLaw.expect (X.pick col j M) (ind fun x ↦ X.Dropped col j x β) ≤ 2 * k / K :=
    h.prob_exists_hit_le hX hcol hη hη' hj hm β
  have h3 := h.mainTerm_le hX hη hη' hj.le hm β
  have h4 := mul_le_mul_of_nonneg_left h2 hA0
  rw [h1, gainError]
  linarith

/-- **The contribution of one block** on an event on which averages hardly grow. -/
theorem Inv.gain_le (hζ : 0 ≤ ζ) {β : B} (hβ : col β = j) {E : (B → Fin m) → Prop}
    (hE : ∀ f : (B → Fin m) → ℝ, (∀ x, 0 ≤ f x) → DependsOn' f (X.ball β) →
      ProductLaw.expect (X.pick col j M) (fun x ↦ if E x then f x else 0) ≤
        (1 + ζ) * ProductLaw.expect (X.pick col j M) f * prob (X.pick col j M) E) :
    (X.mainTerm η K j β - gainError k K U η q C - ζ * (U + 1 -
      (X.mainTerm η K j β - gainError k K U η q C))) * prob (X.pick col j M) E ≤
      ProductLaw.expect (X.pick col j M) fun x ↦
        if E x then X.logGain col j M q C β x else 0 := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  set T := X.mainTerm η K j β - gainError k K U η q C with hT
  have h1 := h.expect_logGain_ge hX hcol hη hη' hj hm hq hq1 hC hβ
  have h2 := hE (fun x ↦ (U + 1) + -1 * X.logGain col j M q C β x)
    (fun x ↦ by linarith [h.logGain_le hX hη hη' hj hm hq hq1 hC β x])
    fun x y hxy ↦ congrArg ((U + 1) + -1 * ·) (X.dependsOn_logGain β x y hxy)
  rw [expect_add, expect_const hpick, expect_const_mul] at h2
  have h3 : ∀ x, (if E x then (U + 1) + -1 * X.logGain col j M q C β x else 0) =
      (U + 1) * (if E x then 1 else 0) +
        -1 * if E x then X.logGain col j M q C β x else 0 := fun x ↦ by split_ifs <;> ring
  simp only [h3] at h2
  rw [expect_add, expect_const_mul, expect_const_mul] at h2
  change (U + 1) * prob (X.pick col j M) E + _ ≤ _ at h2
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + ζ))
    (prob_nonneg hpick E)
  nlinarith

end

end WeakLinks.Sample
