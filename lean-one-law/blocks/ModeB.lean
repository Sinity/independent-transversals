import Mode

/-!
# The bounds of Theorem 7.1 without exact marginals
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

lemma prod_ind {ι : Type*} (B : Finset ι) (p : ι → Prop) :
    ∏ v ∈ B, ind (p v) = ind (∀ v ∈ B, p v) := by
  by_cases h : ∀ v ∈ B, p v
  · rw [ind_true h]; exact prod_eq_one fun v hv => ind_true (h v hv)
  · rw [ind_false h]
    push Not at h
    obtain ⟨v, hv, h⟩ := h
    exact prod_eq_zero hv (ind_false h)

lemma Sys.M_emp {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L) (F : (R → L) → ℝ)
    (z : R → L) : S.M ∅ F z = S.E F := by
  unfold M; simp only [piecewise_empty]

lemma ew_bound {k : ℕ} (k1 : 1 ≤ k) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 10000) {n : ℕ} (hn : n ≤ k) :
    1 ≤ Real.exp (w / k) ^ n ∧ Real.exp (w / k) ^ n ≤ 1 + 2 * w := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn
  constructor
  · exact one_le_pow₀ (Real.one_le_exp (by positivity))
  · rw [← Real.exp_nat_mul]
    have h1 : (n : ℝ) * (w / k) ≤ w := by
      rw [mul_div_assoc', div_le_iff₀ k0, mul_comm w]
      exact mul_le_mul_of_nonneg_right hn' w0
    refine (Real.exp_le_exp.2 h1).trans ((exp_le_quad (by rw [abs_of_nonneg w0]; linarith)).trans ?_)
    nlinarith

namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Dat R V L J)

lemma pm_le (b : Bool) (v : V) : P.pm b v ≤ 1 := by
  have := P.pm1 v
  have h1 := P.pm0 true v
  have h2 := P.pm0 false v
  cases b <;> linarith

lemma M_f_le (v : V) (T : Finset R) (y : R → L) :
    P.pm true v * P.S.M T (P.f true v) y ≤ P.S.M T (P.ν v) y := by
  unfold M
  rw [← P.S.E_smul]
  exact P.S.E_mono fun z => le_add_of_nonneg_right (mul_nonneg (P.pm0 _ _) (P.f0 _ _ _))

/-- the mean of `h_T` -/
lemma block_mean {k : ℕ} (k1 : 1 ≤ k) {M₁ η w : ℝ} (M1 : 1 ≤ M₁) (η0 : 0 ≤ η)
    (hη : 2 * 3 ^ k * η * (M₁ + 1) ≤ 1 / 1000) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 10000)
    (hξ : ∀ n ≤ k, P.a.ξ n ≤ w) (v : V) (hk : (P.Bl v).card ≤ k) (νM : ∀ y, P.ν v y ≤ M₁)
    (hp : P.pm false v ≤ 2 ^ (k + 1) * η) {T : Finset R} (hT : T.card ≤ k)
    (en : (1 / 2) ^ T.card * P.S.E (fun y => P.S.M T (P.ν v) y ^ 2 * ∏ r ∈ T, Wt (P.θ r (y r)))
      ≤ 7 / 10) {j : J}
    (hj : ∀ y, P.h v j y = (1 / 2) ^ T.card * P.hh (Wz (1 / (1000 * k))) v P.j₀ T y) (z : R → L) :
    P.hh (Wz (1 / (1000 * k))) v j ∅ z ≤ 703 / 1000 := by
  have ξ0 := P.a.ξ0 (P.Bl v).card
  have ξ1 := hξ _ hk
  have M0 : 0 ≤ M₁ := by linarith
  -- the mean
  have e1 : P.hh (Wz (1 / (1000 * k))) v j ∅ z
      = P.S.E (fun y => P.ν v y * P.h v j y) + P.a.ξ (P.Bl v).card := by
    have h1 := P.M_ν ∅ v j z
    rw [M_emp, M_emp, M_emp] at h1
    unfold hh
    rw [M_emp, M_emp, prod_empty, card_empty, pow_zero, mul_one, mul_one, h1]
    linear_combination P.a.ξ (P.Bl v).card * P.pm1 v
  have j0 : ∀ b, (fun y => P.f b v y * P.h v P.j₀ y) = P.f b v := fun b => by
    funext y; rw [P.hj]; exact mul_one _
  have Mn : ∀ b y, 0 ≤ P.S.M T (P.f b v) y := fun b y => P.S.M_nonneg (P.f0 b v) _ _
  have Mν : ∀ y, 0 ≤ P.S.M T (P.ν v) y := fun y => P.S.M_nonneg (P.ν0 v) _ _
  have hP0 := P.pm0 false v
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (k + 1) * η * (3 / 2) ^ k := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have c1 : c * (M₁ + 1) ≤ 1 / 1000 := by
    have : (2 : ℝ) ^ k * (3 / 2) ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
    calc c * (M₁ + 1) = 2 * (2 ^ k * (3 / 2) ^ k) * η * (M₁ + 1) := by rw [hc, pow_succ]; ring
      _ ≤ _ := by rw [this]; exact hη
  -- pointwise
  have pt : ∀ y, P.ν v y * P.h v j y ≤ 10011 / 10000 * ((1 / 2) ^ T.card
        * ((P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) * P.ν v y))
      + (w * P.ν v y + c * (M₁ * P.S.M T (P.f false v) y + P.ν v y)) := fun y => by
    have wt1 : ∀ r ∈ T, 0 ≤ Wt (P.θ r (y r)) := fun r _ => by
      linarith [(Wt_bounds (P.θ0 r (y r)) (P.θ1 r (y r))).1]
    have eW : ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r))
        = ((2 : ℝ) ^ (1 / (1000 * k) : ℝ)) ^ T.card * ∏ r ∈ T, Wt (P.θ r (y r)) := by
      unfold Wz; rw [prod_mul_distrib, prod_const]
    have W0 : 0 ≤ ∏ r ∈ T, Wt (P.θ r (y r)) := prod_nonneg wt1
    have W2 : ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r)) ≤ 2 ^ T.card := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun r _ => ?_) fun r _ => (Wz_bounds k1 (P.θ0 _ _) (P.θ1 _ _)).2
      linarith [(Wz_bounds k1 (P.θ0 r (y r)) (P.θ1 r (y r))).1]
    have W3 : 0 ≤ ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r)) := prod_nonneg fun r _ => by
      linarith [(Wz_bounds k1 (P.θ0 r (y r)) (P.θ1 r (y r))).1]
    have t2 := (two_ζ k1 hT).2
    have half : (1 / 2 : ℝ) ^ T.card * 2 ^ T.card = 1 := by rw [← mul_pow]; norm_num
    have half0 : (0 : ℝ) < (1 / 2) ^ T.card := by positivity
    have thr : (1 / 2 : ℝ) ^ T.card * 3 ^ T.card ≤ (3 / 2) ^ k := by
      rw [← mul_pow]
      exact (le_of_eq (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) hT)
    have hν := P.ν0 v y
    -- first mode
    have m1 : (1 / 2) ^ T.card * (P.pm true v * (P.S.M T (P.f true v) y + P.a.ξ (P.Bl v).card)
        * ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r)))
        ≤ 10011 / 10000 * ((1 / 2) ^ T.card * (P.S.M T (P.ν v) y
          * ∏ r ∈ T, Wt (P.θ r (y r)))) + w := by
      have h1 : P.pm true v * (P.S.M T (P.f true v) y + P.a.ξ (P.Bl v).card)
          ≤ P.S.M T (P.ν v) y + w := by
        have h2 := P.M_f_le v T y
        have h3 : P.pm true v * P.a.ξ (P.Bl v).card ≤ w :=
          (mul_le_of_le_one_left ξ0 (P.pm_le true v)).trans ξ1
        linarith
      have h4 := mul_le_mul_of_nonneg_right h1 W3
      have h5 : P.S.M T (P.ν v) y * ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r))
          ≤ 10011 / 10000 * (P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) := by
        rw [eW]
        have := mul_le_mul_of_nonneg_right t2 (mul_nonneg (Mν y) W0)
        linarith
      have h6 := mul_le_mul_of_nonneg_left W2 w0
      have h7 := mul_le_mul_of_nonneg_left (h4.trans (by linarith :
        (P.S.M T (P.ν v) y + w) * ∏ r ∈ T, Wz (1 / (1000 * k)) (P.θ r (y r))
        ≤ 10011 / 10000 * (P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) + w * 2 ^ T.card))
        half0.le
      refine h7.trans (le_of_eq ?_)
      linear_combination w * half
    -- second mode
    have m2 : (1 / 2) ^ T.card * (P.pm false v * (P.S.M T (P.f false v) y + P.a.ξ (P.Bl v).card)
        * 3 ^ T.card) ≤ c * (P.S.M T (P.f false v) y + 1) := by
      have h1 : P.pm false v * (P.S.M T (P.f false v) y + P.a.ξ (P.Bl v).card)
          ≤ 2 ^ (k + 1) * η * (P.S.M T (P.f false v) y + 1) :=
        mul_le_mul hp (by linarith) (add_nonneg (Mn _ _) ξ0) (by positivity)
      have h2 := mul_le_mul h1 thr (by positivity)
        (mul_nonneg (by positivity) (add_nonneg (Mn _ _) zero_le_one))
      rw [hc]
      calc _ = P.pm false v * (P.S.M T (P.f false v) y + P.a.ξ (P.Bl v).card)
            * ((1 / 2) ^ T.card * 3 ^ T.card) := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    have m3 : P.h v j y ≤ 10011 / 10000 * ((1 / 2) ^ T.card * (P.S.M T (P.ν v) y
          * ∏ r ∈ T, Wt (P.θ r (y r)))) + w + c * (P.S.M T (P.f false v) y + 1) := by
      rw [hj]; unfold hh; rw [j0, j0, mul_add]; exact add_le_add m1 m2
    have m4 := mul_le_mul_of_nonneg_left m3 hν
    have m5 : c * (P.ν v y * P.S.M T (P.f false v) y) ≤ c * (M₁ * P.S.M T (P.f false v) y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (νM y) (Mn _ _)) c0
    linarith
  -- the means
  have t1 : P.S.E (fun y => (P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) * P.ν v y)
      = P.S.E (fun y => P.S.M T (P.ν v) y ^ 2 * ∏ r ∈ T, Wt (P.θ r (y r))) := by
    have hg : Dep T (fun y => P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) := fun y y' h => by
      beta_reduce
      rw [P.S.M_congr T (P.ν v) h, prod_congr rfl fun r hr => by rw [h r hr]]
    have := P.S.E_tower T (P.ν v) hg
    rw [show (fun y => (P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) * P.ν v y)
      = fun y => P.ν v y * (P.S.M T (P.ν v) y * ∏ r ∈ T, Wt (P.θ r (y r))) from
      funext fun y => mul_comm _ _, ← this]
    congr 1; funext y; ring
  have t2 : P.S.E (P.S.M T (P.f false v)) = 1 := by
    have := P.S.E_tower T (P.f false v) (g := fun _ => 1) (dep_const _ _)
    simp only [mul_one] at this
    exact this.trans (P.f1 false v)
  have t3 := P.S.E_mono pt
  rw [P.S.E_add, P.S.E_smul, P.S.E_smul, t1, P.S.E_add, P.S.E_smul, P.S.E_smul, P.S.E_add,
    P.S.E_smul, show P.S.E (fun y => P.S.M T (P.f false v) y) = 1 from t2,
    show P.S.E (fun y => P.ν v y) = 1 from P.ν1 v] at t3
  rw [e1]
  linarith

end Dat
end
end Thick
