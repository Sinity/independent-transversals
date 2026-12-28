import Core

/-!
# The numbers for the halving

`Δ_j = D 2^j`, `D` between `q^4` and `2 q^4`, `g_j = q³ (9/5)^j`, `e_j = (10/q) (9/10)^j`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys Filter
noncomputable section

/-- polynomial times exponential -/
lemma poly_exp (B c t : ℝ) (n : ℕ) (c0 : 0 < c) (t0 : 0 < t) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y, Y₀ ≤ Y → B * Y ^ n * Real.exp (-(c * Y)) ≤ t := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop c0)
  have h2 := h1.const_mul (B / c ^ n)
  rw [mul_zero] at h2
  obtain ⟨Y₀, hY⟩ := eventually_atTop.1 (h2.eventually (Iio_mem_nhds t0))
  refine ⟨max 1 Y₀, le_max_left _ _, fun Y h => ?_⟩
  have h3 := hY Y ((le_max_right _ _).trans h)
  refine le_trans (le_of_eq ?_) (le_of_lt h3)
  simp only [comp_apply, id]
  rw [mul_pow]
  field_simp

/-- the numerical part of `HS` -/
structure HN (k nι : ℕ) (U D : ℝ) where
  (δ η : ℝ)
  (g e s₁ s₂ pr : ℕ → ℝ)
  m : ℕ → ℕ
  δ1 : δ ≤ 1
  D1 : 1 ≤ D
  η0 : 0 ≤ η
  η1 : η ≤ 1
  gΔ : ∀ j, g j ≤ D * 2 ^ j
  ge : ∀ j, 0 ≤ g j - g (j + 1) / 2
  e1 : ∀ j, e j ≤ 1 / 2
  s10 : ∀ j, 0 ≤ s₁ j
  s11 : ∀ j, s₁ j ≤ 1
  s20 : ∀ j, 0 ≤ s₂ j
  s21 : ∀ j, s₂ j * (U / (D * 2 ^ (j + 1))) ≤ 1
  hpr : ∀ j, (2 * (D * 2 ^ (j + 1)) + 1)
      * Real.exp (s₁ j ^ 2 * (D * 2 ^ (j + 1)) - s₁ j * (g j - g (j + 1) / 2))
    + 2 ^ k * ((4 * (D * 2 ^ (j + 1))) ^ k * (nι
      * (2 * Real.exp (s₂ j ^ 2 * (U / (D * 2 ^ (j + 1))) * (U + 1) - s₂ j * (e j - e (j + 1))))))
    ≤ pr j
  m1 : ∀ j, 1 ≤ m j
  hm : ∀ j, 7 * (D * 2 ^ (j + 1)) ≤ m j
  small : ∀ j, 4 * (m j : ℝ) ^ 2 * pr j ≤ 1
  loss : ∀ j, 2 ^ (k + 1) * (k + 1) * (4 * m j * pr j) ≤ η / 2 ^ (j + 1)
  e0 : ∀ j, 0 ≤ e j
  g0 : ∀ j, 0 ≤ g j

lemma hn_bound {k nι : ℕ} {Y Δ E x1 x2 : ℝ} (hY : 1 ≤ Y) (Δ1 : 1 ≤ Δ) (hΔ : Δ ≤ 4 * Y ^ 2)
    (h1 : x1 ≤ E) (h2 : x2 ≤ E) (x20 : 0 ≤ x2) (E0 : 0 ≤ E) :
    (2 * Δ + 1) * x1 + 2 ^ k * ((4 * Δ) ^ k * (nι * (2 * x2)))
      ≤ (12 + 2 ^ k * 16 ^ k * nι * 2) * Y ^ (2 * k + 2) * E := by
  have hY2 : (1 : ℝ) ≤ Y ^ 2 := one_le_pow₀ hY
  have hYk : (1 : ℝ) ≤ Y ^ (2 * k) := one_le_pow₀ hY
  have a1 : (2 * Δ + 1) * x1 ≤ 12 * Y ^ (2 * k + 2) * E := by
    have b1 : 2 * Δ + 1 ≤ 12 * Y ^ (2 * k + 2) := by
      rw [pow_add]
      have := mul_le_mul_of_nonneg_right hYk (by positivity : 0 ≤ Y ^ 2)
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (mul_le_mul_of_nonneg_right b1 E0)
  have a2 : (4 * Δ) ^ k ≤ 16 ^ k * Y ^ (2 * k + 2) := by
    calc (4 * Δ) ^ k ≤ (16 * Y ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 16 ^ k * Y ^ (2 * k) := by rw [mul_pow, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  have a3 : 2 ^ k * ((4 * Δ) ^ k * (nι * (2 * x2)))
      ≤ 2 ^ k * ((16 ^ k * Y ^ (2 * k + 2)) * (nι * (2 * E))) := by gcongr
  refine (add_le_add a1 a3).trans (le_of_eq (by ring))

lemma hn_exp1 {q D : ℝ} {j : ℕ} (q1 : 1 ≤ q) (h1 : q ^ 4 ≤ D) (h2 : D ≤ 2 * q ^ 4) {u Δ : ℝ}
    (hu : u = q ^ 3 * (9 / 5) ^ j / 10) (hΔ : Δ = D * 2 ^ (j + 1)) :
    (u / (2 * Δ)) ^ 2 * Δ - u / (2 * Δ) * u ≤ -(1 / 1600 * (q ^ 2 * (81 / 50) ^ j)) := by
  have q0 : 0 < q := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h1
  have Δ0 : 0 < Δ := by rw [hΔ]; positivity
  have e : (u / (2 * Δ)) ^ 2 * Δ - u / (2 * Δ) * u = -(u ^ 2 / (4 * Δ)) := by field_simp; ring
  rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have h3 : Δ ≤ 4 * q ^ 4 * 2 ^ j := by
    rw [hΔ, pow_succ (2 : ℝ) j]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ j)
    linarith
  have h4 : u ^ 2 = 1 / 100 * q ^ 6 * ((81 / 50) ^ j * 2 ^ j) := by
    rw [hu, ← mul_pow]
    have : (81 / 50 * 2 : ℝ) = (9 / 5) ^ 2 := by norm_num
    rw [this, ← pow_mul, mul_comm 2 j, pow_mul]; ring
  rw [h4]
  have := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ 1 / 400 * (q ^ 2 * (81 / 50) ^ j))
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

lemma hn_exp2 {q D U : ℝ} {j : ℕ} (q1 : 1 ≤ q) (U1 : 1 ≤ U) (h1 : q ^ 4 ≤ D) {u Δ : ℝ}
    (hu : u = (9 / 10) ^ j / q) (hΔ : Δ = D * 2 ^ (j + 1)) :
    (u * Δ / (2 * U * (U + 1))) ^ 2 * (U / Δ) * (U + 1) - u * Δ / (2 * U * (U + 1)) * u
      ≤ -(1 / (2 * U * (U + 1)) * (q ^ 2 * (81 / 50) ^ j)) := by
  have q0 : 0 < q := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h1
  have Δ0 : 0 < Δ := by rw [hΔ]; positivity
  have U0 : 0 < U := by linarith
  have U2 : 0 < U + 1 := by linarith
  have e : (u * Δ / (2 * U * (U + 1))) ^ 2 * (U / Δ) * (U + 1) - u * Δ / (2 * U * (U + 1)) * u
      = -(1 / (2 * U * (U + 1)) * (u ^ 2 * Δ / 2)) := by field_simp; ring
  rw [e, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : 2 * q ^ 4 * 2 ^ j ≤ Δ := by
    rw [hΔ, pow_succ (2 : ℝ) j]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ j)
    linarith
  have h4 : u ^ 2 * 2 ^ j = (81 / 50) ^ j / q ^ 2 := by
    rw [hu, div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_mul_eq_mul_div, ← mul_pow]; norm_num
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  have h6 : u ^ 2 * (2 * q ^ 4 * 2 ^ j) = 2 * (q ^ 2 * (81 / 50) ^ j) := by
    calc _ = 2 * q ^ 4 * (u ^ 2 * 2 ^ j) := by ring
      _ = _ := by rw [h4]; field_simp
  linarith

/-- **The numbers for the halving exist.** -/
theorem hn_ex (k nι : ℕ) {U η : ℝ} (U1 : 1 ≤ U) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ q₀ : ℝ, 1 ≤ q₀ ∧ ∀ q, q₀ ≤ q → ∀ D, q ^ 4 ≤ D → D ≤ 2 * q ^ 4 → ∃ h : HN k nι U D,
      h.η = η ∧ h.δ = 1 / (2 * q ^ 4) ∧ h.g 0 = q ^ 3 ∧ h.e 0 = 10 / q := by
  have U0 : 0 < U := by linarith
  set c := 1 / (1600 * U * (U + 1)) with hc
  have c0 : 0 < c := by rw [hc]; positivity
  set B₁ : ℝ := 12 + 2 ^ k * 16 ^ k * nι * 2 with hB1
  have B10 : 0 ≤ B₁ := by rw [hB1]; positivity
  set B₂ : ℝ := (4096 + 2 ^ (k + 1) * (k + 1) * 256) * B₁ with hB2
  obtain ⟨Y₀, Y1, hY⟩ := poly_exp B₂ c η (2 * k + 6) c0 η0
  refine ⟨max 20 Y₀, le_trans (by norm_num) (le_max_left _ _), fun q hq D h1 h2 => ?_⟩
  have q20 : 20 ≤ q := (le_max_left _ _).trans hq
  have qY : Y₀ ≤ q := (le_max_right _ _).trans hq
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  have q4 : 1 ≤ q ^ 4 := one_le_pow₀ q1
  have D1 : 1 ≤ D := q4.trans h1
  have D0 : 0 < D := by linarith
  let g : ℕ → ℝ := fun j => q ^ 3 * (9 / 5) ^ j
  let e : ℕ → ℝ := fun j => 10 / q * (9 / 10) ^ j
  let Δ : ℕ → ℝ := fun j => D * 2 ^ (j + 1)
  have Δ1 : ∀ j, 1 ≤ Δ j := fun j => one_le_mul_of_one_le_of_one_le D1 (one_le_pow₀ one_le_two)
  have hg : ∀ j, g j - g (j + 1) / 2 = q ^ 3 * (9 / 5) ^ j / 10 := fun j => by
    simp only [g]; rw [pow_succ]; ring
  have he : ∀ j, e j - e (j + 1) = (9 / 10) ^ j / q := fun j => by
    simp only [e]; rw [pow_succ]; field_simp; ring
  let Y : ℕ → ℝ := fun j => q ^ 2 * (81 / 50) ^ j
  have Yq : ∀ j, q ≤ Y j := fun j => by
    have h3 : (1 : ℝ) ≤ (81 / 50) ^ j := one_le_pow₀ (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
    simp only [Y]; nlinarith
  have Y1' : ∀ j, 1 ≤ Y j := fun j => q1.trans (Yq j)
  have Y2 : ∀ j, q ^ 4 * 2 ^ j ≤ Y j ^ 2 := fun j => by
    simp only [Y]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, pow_mul (81 / 50 : ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
  have ΔY : ∀ j, Δ j ≤ 4 * Y j ^ 2 := fun j => by
    simp only [Δ]; rw [pow_succ]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ j)
    linarith [Y2 j]
  have E1 : ∀ j, Real.exp ((q ^ 3 * (9 / 5) ^ j / 10 / (2 * Δ j)) ^ 2 * Δ j
      - q ^ 3 * (9 / 5) ^ j / 10 / (2 * Δ j) * (q ^ 3 * (9 / 5) ^ j / 10))
      ≤ Real.exp (-(c * Y j)) := fun j => by
    refine Real.exp_le_exp.2 ((hn_exp1 q1 h1 h2 rfl rfl).trans (neg_le_neg ?_))
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [Y1' j])
    rw [hc]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have E2 : ∀ j, Real.exp (((9 / 10) ^ j / q * Δ j / (2 * U * (U + 1))) ^ 2 * (U / Δ j) * (U + 1)
      - (9 / 10) ^ j / q * Δ j / (2 * U * (U + 1)) * ((9 / 10) ^ j / q))
      ≤ Real.exp (-(c * Y j)) := fun j => by
    refine Real.exp_le_exp.2 ((hn_exp2 q1 U1 h1 rfl rfl).trans (neg_le_neg ?_))
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [Y1' j])
    rw [hc]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  let pr : ℕ → ℝ := fun j => B₁ * Y j ^ (2 * k + 2) * Real.exp (-(c * Y j))
  have pr0 : ∀ j, 0 ≤ pr j := fun j => by
    have := Y1' j
    simp only [pr]; positivity
  have hm8 : ∀ j, ((⌈7 * Δ j⌉₊ : ℕ) : ℝ) ≤ 32 * Y j ^ 2 := fun j => by
    have h3 := (Nat.ceil_lt_add_one (by linarith [Δ1 j] : 0 ≤ 7 * Δ j)).le
    linarith [Δ1 j, ΔY j]
  have tot : ∀ j, (4096 + 2 ^ (k + 1) * (k + 1) * 256) * Y j ^ 4 * pr j ≤ η := fun j => by
    refine le_trans (le_of_eq ?_) (hY (Y j) (qY.trans (Yq j)))
    simp only [pr]; rw [hB2]; ring
  refine ⟨⟨1 / (2 * q ^ 4), η, g, e, fun j => q ^ 3 * (9 / 5) ^ j / 10 / (2 * Δ j),
    fun j => (9 / 10) ^ j / q * Δ j / (2 * U * (U + 1)), pr, fun j => ⌈7 * Δ j⌉₊, ?_, D1, η0.le, η1,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => Nat.le_ceil _, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_⟩, rfl, rfl, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have h3 : (9 / 5 : ℝ) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h4 : q ^ 3 ≤ D := le_trans (pow_le_pow_right₀ q1 (by norm_num)) h1
    exact mul_le_mul h4 h3 (by positivity) D0.le
  · rw [hg]; positivity
  · have h3 : (9 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : 10 / q ≤ 1 / 2 := by rw [div_le_iff₀ q0]; linarith
    have := mul_le_mul h4 h3 (by positivity) (by norm_num)
    simpa using this
  · have := Δ1 j; positivity
  · have h3 := Δ1 j
    rw [div_le_one (by linarith)]
    have h4 : (9 / 5 : ℝ) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h5 : q ^ 3 ≤ D := le_trans (pow_le_pow_right₀ q1 (by norm_num)) h1
    have h6 := mul_le_mul h5 h4 (by positivity) D0.le
    have h7 : Δ j = 2 * (D * 2 ^ j) := by simp only [Δ]; rw [pow_succ]; ring
    have h8 : 0 ≤ D * 2 ^ j := by positivity
    linarith
  · have := Δ1 j; positivity
  · have h3 : 0 < Δ j := by linarith [Δ1 j]
    change (9 / 10) ^ j / q * Δ j / (2 * U * (U + 1)) * (U / Δ j) ≤ 1
    have e1 : (9 / 10) ^ j / q * Δ j / (2 * U * (U + 1)) * (U / Δ j)
        = (9 / 10) ^ j / (q * (2 * (U + 1))) := by field_simp
    rw [e1, div_le_one (by positivity)]
    have h4 : (9 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · rw [hg, he]
    exact hn_bound (Y1' j) (Δ1 j) (ΔY j) (E1 j) (E2 j) (Real.exp_pos _).le (Real.exp_pos _).le
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith [Δ1 j])).ne'
  · have h3 := hm8 j
    have h4 := Y1' j
    have h5 : ((⌈7 * Δ j⌉₊ : ℕ) : ℝ) ^ 2 ≤ (32 * Y j ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    have h6 := mul_le_mul_of_nonneg_right h5 (pr0 j)
    have h7 := tot j
    have h8 : 0 ≤ 2 ^ (k + 1) * (k + 1) * 256 * Y j ^ 4 * pr j := by have := pr0 j; positivity
    nlinarith
  · have h3 := hm8 j
    have h4 := Y1' j
    rw [le_div_iff₀ (by positivity)]
    have h5 : (2 : ℝ) ^ (j + 1) ≤ 2 * Y j ^ 2 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_right q4 (by positivity : (0 : ℝ) ≤ 2 ^ j)
      linarith [Y2 j]
    have h6 : 2 ^ (k + 1) * (k + 1) * (4 * ((⌈7 * Δ j⌉₊ : ℕ) : ℝ) * pr j) * 2 ^ (j + 1)
        ≤ 2 ^ (k + 1) * (k + 1) * (4 * (32 * Y j ^ 2) * pr j) * (2 * Y j ^ 2) := by
      have := pr0 j
      gcongr
    refine h6.trans (le_trans ?_ (tot j))
    have : 0 ≤ 4096 * Y j ^ 4 * pr j := by have := pr0 j; positivity
    nlinarith
  · positivity
  · positivity
  · simp [g]
  · simp [e]

end
end Thick
