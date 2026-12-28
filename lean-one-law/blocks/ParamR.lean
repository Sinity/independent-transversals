import ParamH

/-!
# The numbers for the rounds

`Nm` has all constants that do not depend on `D`. `nm_ex`: they exist.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys Filter
noncomputable section

/-- the constants without `D` -/
structure Nm where
  (k T : ℕ)
  (K H η₁ η₂ K' ζ ε lam p : ℝ)
  ξ : ℕ → ℝ
  k1 : 1 ≤ k
  hT : (T : ℝ) * ε = 1
  ε0 : 0 < ε
  ζ0 : 0 < ζ
  ζ1 : ζ ≤ 1 / 10
  εζ : 100 * ε ≤ ζ
  η0 : 0 < η₁
  η1 : η₁ ≤ 1
  η20 : 0 < η₂
  η21 : η₂ ≤ η₁
  KK : K ≤ K' * η₁
  K1 : 1 ≤ K
  K'1 : 1 ≤ K'
  H1 : 1 ≤ H
  lam0 : 0 < lam
  lamk : 4 * k * lam ≤ η₁ * ε
  pp : p = 13 * k * ε
  g1 : 48 * k * (K' + 1) * p ≤ 1 / 4
  ξ0 : ∀ n, 0 ≤ ξ n
  ξ1 : ∀ n ≤ k, ξ n ≤ 1
  ξζ : ∀ n ≤ k, ξ n ≤ ζ / 80
  ξr : ∀ n' n, n' < n → ξ n' * (2 * K' + 1) + ε * (2 * (H * K') + 2)
    + p * 3 ^ k * (H * K' + 1) ≤ ξ n

/-- the constants for a given `D` -/
def Nm.cst (N : Nm) (D l : ℝ) (D1 : 1 ≤ D) (l0 : 0 ≤ l) : Cst :=
  { N with D := D, l := l, D1 := D1, l0 := l0 }

/-- a small `1/T` -/
lemma eps_ex {k K' A Z ζ ω : ℝ} (k1 : 1 ≤ k) (K'1 : 1 ≤ K') (A0 : 0 < A) (Z0 : 0 < Z)
    (ζ0 : 0 < ζ) (ω0 : 0 < ω) : ∃ (T : ℕ) (ε : ℝ), 0 < ε ∧ (T : ℝ) * ε = 1 ∧ 100 * ε ≤ ζ ∧
      48 * k * (K' + 1) * (13 * k * ε) ≤ 1 / 4 ∧ 48 * k * (K' + 1) * (13 * k * ε) ≤ ω / 2 ∧
      A * ε * Z ≤ 1 ∧ A * ε * Z ≤ ζ / 80 ∧ A * ε * Z ≤ ω ∧ 15 * k ^ 2 * ε ≤ ω := by
  obtain ⟨T, hT⟩ := exists_nat_ge (100 / ζ + 624 * k ^ 2 * (K' + 1) * 4
    + 624 * k ^ 2 * (K' + 1) * (2 / ω) + A * Z + A * Z * (80 / ζ) + A * Z * (1 / ω)
    + 15 * k ^ 2 / ω)
  have p1 : 0 < 100 / ζ := by positivity
  have p2 : 0 < 624 * k ^ 2 * (K' + 1) * 4 := by positivity
  have p3 : 0 < 624 * k ^ 2 * (K' + 1) * (2 / ω) := by positivity
  have p4 : 0 < A * Z := by positivity
  have p5 : 0 < A * Z * (80 / ζ) := by positivity
  have p6 : 0 < A * Z * (1 / ω) := by positivity
  have p7 : 0 < 15 * k ^ 2 / ω := by positivity
  have T0 : (0 : ℝ) < T := by linarith
  have key : ∀ c : ℝ, c ≤ T → c * (1 / T) ≤ 1 := fun c hc => by
    rw [mul_one_div, div_le_one T0]; exact hc
  have e0 : (0 : ℝ) < 1 / T := by positivity
  refine ⟨T, 1 / T, e0, by field_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := key (100 / ζ) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one ζ0] at h
  · have h := key _ (by linarith : 624 * k ^ 2 * (K' + 1) * 4 ≤ T)
    linarith
  · have h := key _ (by linarith : 624 * k ^ 2 * (K' + 1) * (2 / ω) ≤ T)
    have e : 624 * k ^ 2 * (K' + 1) * (2 / ω) * (1 / T)
        = 48 * k * (K' + 1) * (13 * k * (1 / T)) * 2 / ω := by ring
    rw [e, div_le_one ω0] at h; linarith
  · have h := key _ (by linarith : A * Z ≤ T)
    linarith
  · have h := key _ (by linarith : A * Z * (80 / ζ) ≤ T)
    have e : A * Z * (80 / ζ) * (1 / T) = A * (1 / T) * Z * 80 / ζ := by ring
    rw [e, div_le_one ζ0] at h; linarith
  · have h := key _ (by linarith : A * Z * (1 / ω) ≤ T)
    have e : A * Z * (1 / ω) * (1 / T) = A * (1 / T) * Z / ω := by ring
    rwa [e, div_le_one ω0] at h
  · have h := key _ (by linarith : 15 * k ^ 2 / ω ≤ T)
    rwa [div_mul_eq_mul_div, div_le_one ω0] at h

lemma gm_ge {k T : ℕ} {ε ω : ℝ} (k1 : 1 ≤ k) (ε0 : 0 < ε) (hTε : (T : ℝ) * ε = 1)
    (r4 : 15 * (k : ℝ) ^ 2 * ε ≤ ω) (ω1 : ω ≤ 1) :
    1 - ω ≤ (1 - ε) * ((1 - 4 * k * ε) ^ k * (1 - 10 * k ^ 2 * ε ^ 2) ^ T) := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have e2 : k * ε ≤ k ^ 2 * ε := mul_le_mul_of_nonneg_right k2 ε0.le
  have e3 : ε ≤ k * ε := by nlinarith
  have b1 := one_add_mul_le_pow (a := -(4 * k * ε)) (by linarith) k
  have b2 := one_add_mul_le_pow (a := -(10 * (k : ℝ) ^ 2 * ε ^ 2)) (by nlinarith) T
  have b3 : 1 + (T : ℝ) * -(10 * (k : ℝ) ^ 2 * ε ^ 2) = 1 - 10 * k ^ 2 * ε := by
    have : (T : ℝ) * -(10 * (k : ℝ) ^ 2 * ε ^ 2) = -(10 * k ^ 2 * ε * (T * ε)) := by ring
    rw [this, hTε]; ring
  rw [b3, ← sub_eq_add_neg] at b2
  have b4 : 1 + (k : ℝ) * -(4 * k * ε) = 1 - 4 * k ^ 2 * ε := by ring
  rw [b4, ← sub_eq_add_neg] at b1
  have q0 : 0 ≤ (k : ℝ) ^ 2 * ε := by positivity
  have c1 : 0 ≤ 1 - 4 * (k : ℝ) ^ 2 * ε := by linarith
  have c2 : 0 ≤ 1 - 10 * (k : ℝ) ^ 2 * ε := by linarith
  have c3 := mul_le_mul b1 b2 c2 (c1.trans b1)
  have c4 := mul_le_mul_of_nonneg_left c3 (by linarith : 0 ≤ 1 - ε)
  refine le_trans ?_ c4
  have c5 : 1 - 14 * ((k : ℝ) ^ 2 * ε) ≤ (1 - 4 * k ^ 2 * ε) * (1 - 10 * k ^ 2 * ε) := by
    nlinarith [mul_nonneg q0 q0]
  have c6 := mul_le_mul_of_nonneg_left c5 (by linarith : 0 ≤ 1 - ε)
  have := mul_nonneg ε0.le q0
  nlinarith

/-- **The constants for the rounds exist.** -/
theorem nm_ex {k : ℕ} (k1 : 1 ≤ k) {K H η₁ η₂ ζ ω : ℝ} (K1 : 1 ≤ K) (H1 : 1 ≤ H) (η0 : 0 < η₁)
    (η1 : η₁ ≤ 1) (η20 : 0 < η₂) (η21 : η₂ ≤ η₁) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1 / 10) (ω0 : 0 < ω)
    (ω1 : ω ≤ 1) : ∃ N : Nm, N.k = k ∧ N.K = K ∧ N.H = H ∧ N.η₁ = η₁ ∧ N.η₂ = η₂ ∧ N.ζ = ζ ∧
      (∀ n ≤ k, N.ξ n ≤ ω) ∧ Real.exp (48 * N.k * (N.K' + 1) * N.p) ≤ 1 + ω ∧
      1 - ω ≤ (1 - N.ε) * ((1 - 4 * N.k * N.ε) ^ N.k * (1 - 10 * N.k ^ 2 * N.ε ^ 2) ^ N.T) := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨K', K'1, KK⟩ : ∃ K' : ℝ, 1 ≤ K' ∧ K ≤ K' * η₁ :=
    ⟨K / η₁, by rw [le_div_iff₀ η0]; linarith, by rw [div_mul_cancel₀ _ η0.ne']⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (H * K') + 2 + 13 * k * 3 ^ k * (H * K' + 1) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have G1 : 1 ≤ 2 * K' + 2 := by linarith
  obtain ⟨T, ε, ε0, hTε, r1, r2, r3, r4, r5, r6, r7⟩ := eps_ex (Z := (2 * K' + 2) ^ k) k1' K'1 A0
    (by positivity) ζ0 ω0
  have ξk : ∀ n ≤ k, A * ε * (2 * K' + 2) ^ n ≤ A * ε * (2 * K' + 2) ^ k := fun n hn =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G1 hn) (by positivity)
  have ξr : ∀ n' n, n' < n → A * ε * (2 * K' + 2) ^ n' * (2 * K' + 1) + ε * (2 * (H * K') + 2)
      + 13 * k * ε * 3 ^ k * (H * K' + 1) ≤ A * ε * (2 * K' + 2) ^ n := fun n' n hn => by
    have h5 : A * ε * (2 * K' + 2) ^ (n' + 1) ≤ A * ε * (2 * K' + 2) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G1 hn) (by positivity)
    refine le_trans ?_ h5
    have h6 : A * ε ≤ A * ε * (2 * K' + 2) ^ n' :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ G1)
    have h7 : A * ε = ε * (2 * (H * K') + 2) + 13 * k * ε * 3 ^ k * (H * K' + 1) := by
      rw [hA]; ring
    have h8 : A * ε * (2 * K' + 2) ^ (n' + 1)
        = A * ε * (2 * K' + 2) ^ n' * (2 * K' + 1) + A * ε * (2 * K' + 2) ^ n' := by
      rw [pow_succ]; ring
    rw [h8]; linarith
  have lk : 4 * (k : ℝ) * (η₁ * ε / (4 * k)) = η₁ * ε := by field_simp
  refine ⟨⟨k, T, K, H, η₁, η₂, K', ζ, ε, η₁ * ε / (4 * k), 13 * k * ε,
    fun n => A * ε * (2 * K' + 2) ^ n, k1, hTε, ε0, ζ0, ζ1, r1, η0, η1, η20, η21, KK, K1, K'1, H1,
    by positivity, lk.le, rfl, r2, fun n => by positivity, fun n hn => (ξk n hn).trans r4,
    fun n hn => (ξk n hn).trans r5, ξr⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    fun n hn => (ξk n hn).trans r6, ?_, gm_ge k1 ε0 hTε r7 ω1⟩
  change Real.exp (48 * k * (K' + 1) * (13 * k * ε)) ≤ 1 + ω
  have y0 : 0 ≤ 48 * k * (K' + 1) * (13 * k * ε) := by positivity
  have h5 := exp_le_quad (y := 48 * k * (K' + 1) * (13 * k * ε)) (by
    rw [abs_of_nonneg y0]; linarith)
  have h6 : (48 * k * (K' + 1) * (13 * k * ε)) ^ 2 ≤ 48 * k * (K' + 1) * (13 * k * ε) := by
    rw [pow_two]; exact mul_le_of_le_one_left y0 (by linarith)
  linarith

end
end Thick
