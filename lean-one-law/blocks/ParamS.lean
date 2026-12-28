import ParamR

/-!
# The bad events are rare for large `D`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys Filter
noncomputable section

/-- the best exponent -/
lemma opt_exp {s V u x : ℝ} (s0 : 0 < s) (V0 : 0 < V) (h : 4 * s * V * x ≤ u ^ 2) :
    (u / (2 * s * V)) ^ 2 * s * V - u / (2 * s * V) * u ≤ -x := by
  have e : (u / (2 * s * V)) ^ 2 * s * V - u / (2 * s * V) * u = -(u ^ 2 / (4 * s * V)) := by
    field_simp; ring
  rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith

lemma rare_num {k T m : ℕ} {q D E p₀ B₁ ω t K ε η₂ : ℝ} {nJ : ℕ} (q1 : 1 ≤ q)
    (h1 : q ^ 4 ≤ D) (h2 : D ≤ 2 * q ^ 4) (k1 : 1 ≤ k) (E0 : 0 < E) (K1 : 1 ≤ K)
    (ε0 : 0 < ε) (η0 : 0 < η₂) (ω0 : 0 < ω) (ω1 : ω ≤ 1)
    (hm : (m : ℝ) ≤ (1 + 8 * k * D ^ 2) ^ 2 + 1) (p0 : 0 ≤ p₀)
    (hp : p₀ ≤ B₁ * q ^ (4 * k + 4) * E) (t1 : t ≤ 1)
    (t2 : t * (4 ^ k * (2 * K)) ≤ ε * η₂) (t3 : t * (2 * (T + 1)) ≤ ω)
    (hY : 8 * (2592 * k ^ 2) ^ 2 * B₁ * q ^ (8 * k + 36) * E ≤ t) :
    4 * (m : ℝ) ^ 2 * p₀ ≤ 1 ∧
    (1 + 4 * m * p₀) ^ m ≤ 1 + ε * ((1 / (2 * D)) ^ k * η₂ / (2 * K)) ∧
    ((1 + 4 * m * p₀) ^ m) ^ (T + 1) ≤ 1 + ω := by
  have q0 : 0 < q := by linarith
  have q4 : 1 ≤ q ^ 4 := one_le_pow₀ q1
  have D1 : 1 ≤ D := q4.trans h1
  have D0 : 0 < D := by linarith
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have m2 : (m : ℝ) ≤ 2592 * k ^ 2 * q ^ 16 := by
    have a1 : 1 ≤ k * D ^ 2 := one_le_mul_of_one_le_of_one_le k1' (one_le_pow₀ D1)
    have a2 : (1 + 8 * k * D ^ 2) ^ 2 ≤ (9 * (k * D ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have a3 : 1 ≤ (k * D ^ 2) ^ 2 := one_le_pow₀ a1
    have a4 : (k * D ^ 2) ^ 2 ≤ (k * (2 * q ^ 4) ^ 2) ^ 2 := by gcongr
    have a5 : (k * (2 * q ^ 4) ^ 2) ^ 2 = 16 * (k ^ 2 * q ^ 16) := by ring
    nlinarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have B0 : 0 ≤ B₁ * q ^ (4 * k + 4) * E := p0.trans hp
  -- main estimate
  have main : 8 * (m : ℝ) ^ 2 * p₀ * q ^ (4 * k) ≤ t := by
    refine le_trans ?_ hY
    have a1 : 8 * (m : ℝ) ^ 2 * p₀ * q ^ (4 * k)
        ≤ 8 * (2592 * k ^ 2 * q ^ 16) ^ 2 * (B₁ * q ^ (4 * k + 4) * E) * q ^ (4 * k) := by gcongr
    refine a1.trans (le_of_eq ?_)
    have : q ^ (8 * k + 36) = (q ^ 16) ^ 2 * q ^ (4 * k + 4) * q ^ (4 * k) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [this]; ring
  have qk : 1 ≤ q ^ (4 * k) := one_le_pow₀ q1
  have y0 : 0 ≤ 8 * (m : ℝ) ^ 2 * p₀ := by positivity
  have y1 : 8 * (m : ℝ) ^ 2 * p₀ ≤ t := (le_mul_of_one_le_right y0 qk).trans main
  have g1 : (1 + 4 * m * p₀) ^ m ≤ 1 + 8 * (m : ℝ) ^ 2 * p₀ := by
    have a1 : (1 + 4 * m * p₀) ^ m ≤ Real.exp (m * (4 * m * p₀)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * m * p₀)]) _
    have a0 : 0 ≤ m * (4 * m * p₀) := by positivity
    have a2 : m * (4 * m * p₀) ≤ 1 := by nlinarith
    have a3 := exp_le_quad (y := m * (4 * m * p₀)) (by rwa [abs_of_nonneg a0])
    have a4 : (m * (4 * m * p₀)) ^ 2 ≤ m * (4 * m * p₀) := by
      rw [pow_two]; exact mul_le_of_le_one_left a0 a2
    refine a1.trans (a3.trans ?_)
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · refine g1.trans (add_le_add_right ?_ 1)
    have a1 : (1 / (4 * q ^ 4)) ^ k ≤ (1 / (2 * D)) ^ k :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (by linarith)) k
    have a2 : (1 / (4 * q ^ 4)) ^ k = 1 / (4 ^ k * q ^ (4 * k)) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul]
    rw [a2] at a1
    have a3 : ε * (1 / (4 ^ k * q ^ (4 * k)) * η₂ / (2 * K))
        ≤ ε * ((1 / (2 * D)) ^ k * η₂ / (2 * K)) := by gcongr
    refine le_trans ?_ a3
    have a4 : ε * (1 / (4 ^ k * q ^ (4 * k)) * η₂ / (2 * K))
        = ε * η₂ / (4 ^ k * (2 * K)) / q ^ (4 * k) := by field_simp
    rw [a4, le_div_iff₀ (by positivity)]
    refine main.trans ?_
    rw [le_div_iff₀ (by positivity)]; exact t2
  · have b0 : 0 ≤ (T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀) := by positivity
    have b1 : (T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀) ≤ ω / 2 := by
      have := mul_le_mul_of_nonneg_left y1 (by positivity : (0 : ℝ) ≤ T + 1)
      linarith
    have b2 : ((1 + 4 * m * p₀) ^ m) ^ (T + 1)
        ≤ Real.exp ((T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀)) := by
      have h := Real.exp_nat_mul (T + 1) (8 * (m : ℝ) ^ 2 * p₀)
      push_cast at h
      rw [h]
      refine pow_le_pow_left₀ (by positivity) (g1.trans ?_) _
      linarith [Real.add_one_le_exp (8 * (m : ℝ) ^ 2 * p₀)]
    have b3 := exp_le_quad (y := (T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀)) (by
      rw [abs_of_nonneg b0]; linarith)
    have b4 : ((T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀)) ^ 2 ≤ (T + 1 : ℝ) * (8 * (m : ℝ) ^ 2 * p₀) := by
      rw [pow_two]; exact mul_le_of_le_one_left b0 (by linarith)
    linarith

/-- three exponents -/
lemma exps {k : ℕ} {q D U lε K' ε ζ p c : ℝ} (q1 : 1 ≤ q) (h1 : q ^ 4 ≤ D) (k1 : (1 : ℝ) ≤ k)
    (U1 : 1 ≤ U) (l0 : 0 < lε) (l1 : lε ≤ 1) (K0 : 0 < K') (ε0 : 0 < ε) (ε1 : ε ≤ 1) (ζ0 : 0 < ζ)
    (ζ1 : ζ ≤ 1) (p0 : 0 < p) (c0 : 0 < c) (c1 : c * (16 * U ^ 2 * k) ≤ lε ^ 2)
    (c2 : c * (16 * k * (K' + 1)) ≤ ε ^ 3 * (ζ / 20) ^ 2) (c3 : c * (24 * k) ≤ ε ^ 2 * p) :
    ∃ τ₁ τ₂ τ₃ : ℝ, 0 ≤ τ₁ ∧ 0 ≤ τ₂ ∧ 0 ≤ τ₃ ∧ τ₁ * (2 * U / D * (k * (2 * q ^ 3))) ≤ 1 ∧
      τ₂ * (k * (2 * q ^ 3) * (K' + 1)) ≤ 1 ∧ τ₃ * (k * (2 * q ^ 3)) ≤ 1 ∧
      τ₁ ^ 2 * (2 * U / D * (k * (2 * q ^ 3))) * U - τ₁ * lε ≤ -(c * q) ∧
      τ₂ ^ 2 * (k * (2 * q ^ 3) * (K' + 1)) * (2 * (ε * D)) - τ₂ * (ε ^ 2 * (ζ / 20) * D)
        ≤ -(c * q) ∧
      τ₃ ^ 2 * (k * (2 * q ^ 3)) * (3 * (p * D)) - τ₃ * (ε * (p * D)) ≤ -(c * q) := by
  have q0 : 0 < q := by linarith
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) h1
  have U0 : 0 < U := by linarith
  have k0 : (0 : ℝ) < k := by linarith
  refine ⟨lε / (2 * (2 * U / D * (k * (2 * q ^ 3))) * U),
    (ε ^ 2 * (ζ / 20) * D) / (2 * (k * (2 * q ^ 3) * (K' + 1)) * (2 * (ε * D))),
    (ε * (p * D)) / (2 * (k * (2 * q ^ 3)) * (3 * (p * D))), by positivity, by positivity,
    by positivity, ?_, ?_, ?_, opt_exp (by positivity) U0 ?_,
    opt_exp (by positivity) (by positivity) ?_, opt_exp (by positivity) (by positivity) ?_⟩
  · have e : lε / (2 * (2 * U / D * (k * (2 * q ^ 3))) * U) * (2 * U / D * (k * (2 * q ^ 3)))
        = lε / (2 * U) := by field_simp
    rw [e, div_le_one (by positivity)]; linarith
  · have e : (ε ^ 2 * (ζ / 20) * D) / (2 * (k * (2 * q ^ 3) * (K' + 1)) * (2 * (ε * D)))
        * (k * (2 * q ^ 3) * (K' + 1)) = ε * ζ / 80 := by field_simp; ring
    rw [e]
    have := mul_le_mul ε1 ζ1 ζ0.le zero_le_one
    linarith
  · have e : (ε * (p * D)) / (2 * (k * (2 * q ^ 3)) * (3 * (p * D))) * (k * (2 * q ^ 3))
        = ε / 6 := by field_simp; ring
    rw [e]; linarith
  · have e : 4 * (2 * U / D * (k * (2 * q ^ 3))) * U * (c * q)
        = c * (16 * U ^ 2 * k) * (q ^ 4 / D) := by field_simp; ring
    rw [e]
    have h : q ^ 4 / D ≤ 1 := by rw [div_le_one D0]; exact h1
    exact (mul_le_of_le_one_right (by positivity) h).trans c1
  · have e : 4 * (k * (2 * q ^ 3) * (K' + 1)) * (2 * (ε * D)) * (c * q)
        = c * (16 * k * (K' + 1)) * (ε * D) * q ^ 4 := by ring
    rw [e]
    have h2 : c * (16 * k * (K' + 1)) * (ε * D) * q ^ 4
        ≤ ε ^ 3 * (ζ / 20) ^ 2 * (ε * D) * D := by gcongr
    exact h2.trans (le_of_eq (by ring))
  · have e : 4 * (k * (2 * q ^ 3)) * (3 * (p * D)) * (c * q) = c * (24 * k) * (p * D) * q ^ 4 := by
      ring
    rw [e]
    have h2 : c * (24 * k) * (p * D) * q ^ 4 ≤ ε ^ 2 * p * (p * D) * D := by gcongr
    exact h2.trans (le_of_eq (by ring))

lemma p0_bound {k T nJ : ℕ} {q D E : ℝ} (q1 : 1 ≤ q) (D0 : 0 < D) (h2 : D ≤ 2 * q ^ 4)
    (E0 : 0 < E) :
    3 * (k * (2 ^ k * ((4 * D) ^ k * ((nJ + 1) * (2 * E)))) + k * (4 * D * (T * E))
      + k * (4 * D * E))
    ≤ 3 * (k * (2 ^ k * (8 ^ k * ((nJ + 1) * 2))) + 8 * k * T + 8 * k) * q ^ (4 * k + 4) * E := by
  have q0 : 0 < q := by linarith
  have a1 : (4 * D) ^ k ≤ 8 ^ k * q ^ (4 * k + 4) := by
    calc (4 * D) ^ k ≤ (8 * q ^ 4) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 8 ^ k * q ^ (4 * k) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by omega)) (by positivity)
  have a2 : 4 * D ≤ 8 * q ^ (4 * k + 4) := by
    have : q ^ 4 ≤ q ^ (4 * k + 4) := pow_le_pow_right₀ q1 (by omega)
    linarith
  have b1 : k * (2 ^ k * ((4 * D) ^ k * ((nJ + 1) * (2 * E))))
      ≤ k * (2 ^ k * (8 ^ k * q ^ (4 * k + 4) * ((nJ + 1) * (2 * E)))) := by gcongr
  have b2 : k * (4 * D * (T * E)) ≤ k * (8 * q ^ (4 * k + 4) * (T * E)) := by gcongr
  have b3 : k * (4 * D * E) ≤ k * (8 * q ^ (4 * k + 4) * E) := by gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b1 b2) b3) (by norm_num)).trans
    (le_of_eq (by ring))

/-- **The bad events are rare for large `D`.** -/
theorem rare_ex (N : Nm) (nJ : ℕ) {ω : ℝ} (ω0 : 0 < ω) (ω1 : ω ≤ 1) :
    ∃ q₀ : ℝ, 1 ≤ q₀ ∧ ∀ q, q₀ ≤ q → ∀ D, q ^ 4 ≤ D → D ≤ 2 * q ^ 4 → ∀ D1 l0,
      ∃ C : (N.cst D (2 * q ^ 3) D1 l0).Rare nJ, C.Q ^ (N.T + 1) ≤ 1 + ω := by
  have k1 := N.k1
  have k1' : (1 : ℝ) ≤ N.k := by exact_mod_cast k1
  have ε0 := N.ε0
  have ζ0 := N.ζ0
  have ε1 : N.ε ≤ 1 := by linarith [N.εζ, N.ζ1]
  have p0 : 0 < N.p := by rw [N.pp]; positivity
  have U1 : 1 ≤ N.K * N.H := one_le_mul_of_one_le_of_one_le N.K1 N.H1
  have K'1 := N.K'1
  have l0 : 0 < N.lam * N.ε := mul_pos N.lam0 ε0
  have l1 : N.lam * N.ε ≤ 1 := by
    have h1 : N.lam ≤ 1 := by
      have h2 := N.lamk
      have h3 : N.η₁ * N.ε ≤ 1 := mul_le_one₀ N.η1 ε0.le ε1
      have h4 : N.lam ≤ N.k * N.lam := le_mul_of_one_le_left N.lam0.le k1'
      have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ N.k) N.lam0.le
      linarith
    exact mul_le_one₀ h1 ε0.le ε1
  -- the exponent
  obtain ⟨c, c0, c1, c2, c3⟩ : ∃ c : ℝ, 0 < c ∧ c * (16 * (N.K * N.H) ^ 2 * N.k) ≤ (N.lam * N.ε) ^ 2 ∧
      c * (16 * N.k * (N.K' + 1)) ≤ N.ε ^ 3 * (N.ζ / 20) ^ 2 ∧ c * (24 * N.k) ≤ N.ε ^ 2 * N.p := by
    have a1 : 0 < 16 * (N.K * N.H) ^ 2 * N.k := by positivity
    have a2 : 0 < 16 * N.k * (N.K' + 1) := by positivity
    have a3 : (0 : ℝ) < 24 * N.k := by positivity
    refine ⟨min ((N.lam * N.ε) ^ 2 / (16 * (N.K * N.H) ^ 2 * N.k))
      (min (N.ε ^ 3 * (N.ζ / 20) ^ 2 / (16 * N.k * (N.K' + 1))) (N.ε ^ 2 * N.p / (24 * N.k))),
      by positivity, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ a1]; exact min_le_left _ _
    · rw [← le_div_iff₀ a2]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ a3]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the target
  have K0 : 0 < N.K := by linarith [N.K1]
  have η0 := N.η20
  obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * (4 ^ N.k * (2 * N.K)) ≤ N.ε * N.η₂ ∧
      t * (2 * (N.T + 1)) ≤ ω := by
    have a1 : 0 < 4 ^ N.k * (2 * N.K) := by positivity
    have a2 : (0 : ℝ) < 2 * (N.T + 1) := by positivity
    refine ⟨min 1 (min (N.ε * N.η₂ / (4 ^ N.k * (2 * N.K))) (ω / (2 * (N.T + 1)))),
      by positivity, min_le_left _ _, ?_, ?_⟩
    · rw [← le_div_iff₀ a1]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ a2]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨B₁, hB⟩ : ∃ B₁ : ℝ, B₁ = 3 * (N.k * (2 ^ N.k * (8 ^ N.k * ((nJ + 1) * 2)))
    + 8 * N.k * N.T + 8 * N.k) := ⟨_, rfl⟩
  obtain ⟨Y₀, Y1, hY⟩ := poly_exp (8 * (2592 * N.k ^ 2) ^ 2 * B₁) c t (8 * N.k + 36) c0 t0
  refine ⟨Y₀, Y1, fun q hq D h1 h2 D1 l0' => ?_⟩
  have q1 : 1 ≤ q := Y1.trans hq
  have D0 : 0 < D := by linarith
  have E0 : 0 < Real.exp (-(c * q)) := Real.exp_pos _
  obtain ⟨τ₁, τ₂, τ₃, x1, x2, x3, y1, y2, y3, z1, z2, z3⟩ := exps q1 h1 k1' U1 l0 l1
    (by linarith : 0 < N.K') ε0 ε1 ζ0 (by linarith [N.ζ1]) p0 c0 c1 c2 c3
  have hpb := p0_bound (k := N.k) (T := N.T) (nJ := nJ) q1 D0 h2 E0
  rw [← hB] at hpb
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℝ, P1 = N.k * (2 ^ N.k * ((4 * D) ^ N.k * ((nJ + 1)
    * (2 * Real.exp (-(c * q)))))) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℝ, P2 = N.k * (4 * D * (N.T * Real.exp (-(c * q)))) := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P3 : ℝ, P3 = N.k * (4 * D * Real.exp (-(c * q))) := ⟨_, rfl⟩
  have P10 : 0 ≤ P1 := by rw [hP1]; positivity
  have P20 : 0 ≤ P2 := by rw [hP2]; positivity
  have P30 : 0 ≤ P3 := by rw [hP3]; positivity
  rw [← hP1, ← hP2, ← hP3] at hpb
  have hm : ((⌈(1 + 8 * N.k * D ^ 2) ^ 2⌉₊ : ℕ) : ℝ) ≤ (1 + 8 * N.k * D ^ 2) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨r1, r2, r3⟩ := rare_num (nJ := nJ) (p₀ := 3 * (P1 + P2 + P3)) q1 h1 h2 k1 E0 N.K1 ε0 η0
    ω0 ω1 hm (by positivity) hpb t1 t2 t3 (hY q hq)
  refine ⟨⟨τ₁, τ₂, τ₃, 3 * (P1 + P2 + P3), ⌈(1 + 8 * N.k * D ^ 2) ^ 2⌉₊, x1, x2, x3, y1, y2, y3,
    ?_, ?_, ?_, ?_, Nat.le_ceil _, r1, r2⟩, r3⟩
  · refine le_trans (b := P1) ?_ (by linarith)
    rw [hP1]
    have : (0 : ℝ) < (4 * D) ^ N.k := by positivity
    have z1' := Real.exp_le_exp.2 z1
    change N.k * (2 ^ N.k * ((4 * D) ^ N.k * ((nJ + 1) * (2 * Real.exp
      (τ₁ ^ 2 * (2 * (N.K * N.H) / D * (N.k * (2 * q ^ 3))) * (N.K * N.H) - τ₁ * (N.lam * N.ε)))))) ≤ _
    gcongr
  · refine le_trans (b := P2) ?_ (by linarith)
    rw [hP2]
    have z2' := Real.exp_le_exp.2 z2
    change N.k * (4 * D * (N.T * Real.exp (τ₂ ^ 2 * (N.k * (2 * q ^ 3) * (N.K' + 1))
      * (2 * (N.ε * D)) - τ₂ * (N.ε ^ 2 * (N.ζ / 20) * D)))) ≤ _
    gcongr
  · refine le_trans (b := P3) ?_ (by linarith)
    rw [hP3]
    have z3' := Real.exp_le_exp.2 z3
    change N.k * (4 * D * Real.exp (τ₃ ^ 2 * (N.k * (2 * q ^ 3)) * (3 * (N.p * D))
      - τ₃ * (N.ε * (N.p * D)))) ≤ _
    gcongr
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

end
end Thick
