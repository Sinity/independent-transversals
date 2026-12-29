module

public import Uncontract.Blocks

/-! # The polynomials `W`: growth at `e = 1`, and the limit `e → 0` -/

@[expose] public section

namespace Uncontract

theorem W_nonneg_mono {e : ℝ} (he : 0 ≤ e) : ∀ j,
    (∀ u, 0 ≤ u → 0 ≤ W e j u) ∧ ∀ u v, 0 ≤ u → u ≤ v → W e j u ≤ W e j v
  | 0 => ⟨fun u hu => by simp only [W]; linarith, fun u v _ h => by simp only [W]; linarith⟩
  | j + 1 => by
    obtain ⟨h0, h1⟩ := W_nonneg_mono he j
    have hj : 0 ≤ e ^ j := by positivity
    refine ⟨fun u hu => ?_, fun u v hu huv => ?_⟩
    · have a := h0 (u / 2) (by linarith)
      have b := h1 (u / 2) ((e ^ j + u) / 2) (by linarith) (by linarith)
      rw [W_succ]; nlinarith
    · have a := h0 (u / 2) (by linarith)
      have b := h1 (u / 2) ((e ^ j + u) / 2) (by linarith) (by linarith)
      have a' := h1 (u / 2) (v / 2) (by linarith) (by linarith)
      have b' := h1 ((e ^ j + u) / 2) ((e ^ j + v) / 2) (by linarith) (by linarith)
      have c' := h1 (v / 2) ((e ^ j + v) / 2) (by linarith) (by linarith)
      rw [W_succ, W_succ]
      nlinarith [mul_nonneg a (sub_nonneg.2 b'),
        mul_nonneg (sub_nonneg.2 a') (sub_nonneg.2 (a'.trans c')),
        mul_nonneg (sub_nonneg.2 a') (sub_nonneg.2 c')]

theorem W_nonneg {e : ℝ} (he : 0 ≤ e) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ W e j u :=
  (W_nonneg_mono he j).1 u hu

theorem W_mono {e : ℝ} (he : 0 ≤ e) (j : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    W e j u ≤ W e j v := (W_nonneg_mono he j).2 u v hu h

theorem mul_le_W_succ {e : ℝ} (he : 0 ≤ e) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    W e j (u / 2) * W e j ((e ^ j + u) / 2) ≤ W e (j + 1) u := by
  have hj : 0 ≤ e ^ j := by positivity
  have a := W_nonneg he j (show 0 ≤ u / 2 by linarith)
  have b := W_mono he j (show 0 ≤ u / 2 by linarith) (show u / 2 ≤ (e ^ j + u) / 2 by linarith)
  rw [W_succ]; nlinarith

theorem W_succ_le {e : ℝ} (j : ℕ) (u : ℝ) :
    W e (j + 1) u ≤ 2 * W e j (u / 2) * W e j ((e ^ j + u) / 2) := by
  rw [W_succ]; nlinarith [sq_nonneg (W e j (u / 2))]

/-! ## Growth -/

theorem W_two (u : ℝ) : W 1 2 u = u * (u + 4) * (u ^ 2 + 8 * u + 10) / 16 := by
  simp only [W, one_pow]; ring

theorem W_three (u : ℝ) : W 1 3 u = 2 * W 1 2 (u / 2) * W 1 2 ((1 + u) / 2) - W 1 2 (u / 2) ^ 2 := by
  rw [W_succ, one_pow]

theorem W_three_ge {u : ℝ} (hu : 0 ≤ u) : 5 * u ≤ W 1 3 u := by
  rw [W_three, W_two, W_two, ← sub_nonneg]
  ring_nf
  positivity

theorem W_four_ge {u : ℝ} (hu : 0 ≤ u) : 24 * u ≤ W 1 4 u := by
  have h1 := W_three_ge (show 0 ≤ u / 2 by linarith)
  have h2 : 10 ≤ 2 * W 1 3 ((1 + u) / 2) - W 1 3 (u / 2) := by
    rw [W_three, W_three]
    simp only [W_two]
    rw [← sub_nonneg]
    ring_nf
    positivity
  have h : W 1 4 u = W 1 3 (u / 2) * (2 * W 1 3 ((1 + u) / 2) - W 1 3 (u / 2)) := by
    rw [W_succ, one_pow]; ring
  rw [h]
  nlinarith

theorem W_ge : ∀ (i : ℕ) {u : ℝ}, 0 ≤ u → 4 * 6 ^ 2 ^ i * u ≤ W 1 (i + 4) u
  | 0, u, hu => by have := W_four_ge hu; norm_num at this ⊢; linarith
  | i + 1, u, hu => by
    have h1 := W_ge i (show 0 ≤ u / 2 by linarith)
    have h2 := W_ge i (show 0 ≤ (1 + u) / 2 by linarith)
    have h := mul_le_W_succ zero_le_one (i + 4) hu
    rw [one_pow] at h
    rw [show i + 1 + 4 = i + 4 + 1 by ring]
    refine le_trans ?_ h
    refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (W_nonneg zero_le_one _ (by linarith)))
    rw [pow_succ 2 i, pow_mul]
    set q : ℝ := 6 ^ 2 ^ i
    have hq : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith [mul_nonneg hq (sq_nonneg u)]

theorem exp_lt_pow (x : ℝ) (n : ℕ) (a : ℝ) (h : Real.exp x < a) (hn : n ≠ 0) :
    Real.exp (n * x) < a ^ n := by
  rw [Real.exp_natCast_mul]; exact pow_lt_pow_left₀ h (Real.exp_pos x).le hn

/-- The exponential surplus of the count. -/
theorem exp_lt_W (j : ℕ) (hj : 1 ≤ j) : Real.exp (0.093 * 2 ^ j) < W 1 j (1 / 2) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have root : ∀ (x a : ℝ) (p q : ℕ), q ≠ 0 → 0 ≤ a → q * x ≤ p →
      (2.7182818286 : ℝ) ^ p < a ^ q → Real.exp x < a := by
    intro x a p q hq ha hx h
    refine lt_of_pow_lt_pow_left₀ q ha ?_
    rw [← Real.exp_natCast_mul]
    calc Real.exp (q * x) ≤ Real.exp (p * 1) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ p := by rw [← Real.exp_natCast_mul]
      _ ≤ 2.7182818286 ^ p := pow_le_pow_left₀ (Real.exp_pos 1).le he.le p
      _ < a ^ q := h
  match j, hj with
  | 1, _ =>
    refine root _ _ 1 5 (by norm_num) ?_ (by norm_num) ?_ <;> norm_num [W]
  | 2, _ =>
    refine root _ _ 1 2 (by norm_num) ?_ (by norm_num) ?_ <;> rw [W_two] <;> norm_num
  | 3, _ =>
    refine root _ _ 1 1 (by norm_num) ?_ (by norm_num) ?_ <;>
      rw [W_three, W_two, W_two] <;> norm_num
  | i + 4, _ =>
    have h := W_ge i (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h6 : Real.exp 1.488 < 6 := root _ _ 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := exp_lt_pow 1.488 (2 ^ i) 6 h6 (by positivity)
    have h' : (0.093 : ℝ) * 2 ^ (i + 4) = ((2 ^ i : ℕ) : ℝ) * 1.488 := by push_cast; ring
    rw [h']
    have hp : (0 : ℝ) < 6 ^ 2 ^ i := by positivity
    linarith

/-! ## Small shores of high level -/

theorem W_small : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ e, 0 < e → e ≤ 1 → ∀ x, 0 ≤ x → x ≤ 2 →
    W e j (x * e ^ j) ≤ 2 * x * e ^ (2 ^ j - 1) * (1 + K * e)
  | 0 => ⟨0, le_rfl, fun e _ _ x _ _ => by simp [W]⟩
  | j + 1 => by
    obtain ⟨K, hK, h⟩ := W_small j
    refine ⟨2 * K + K ^ 2 + 2 * (1 + K) ^ 2, by positivity, fun e he he1 x hx hx2 => ?_⟩
    have hej : 0 < e ^ j := by positivity
    have h1 := h e he he1 (x * e / 2) (by positivity) (by nlinarith)
    have h2 := h e he he1 ((1 + x * e) / 2) (by positivity) (by nlinarith)
    have a1 : x * e ^ (j + 1) / 2 = x * e / 2 * e ^ j := by ring
    have a2 : (e ^ j + x * e ^ (j + 1)) / 2 = (1 + x * e) / 2 * e ^ j := by ring
    refine (W_succ_le j _).trans ?_
    rw [a1, a2]
    set q := e ^ (2 ^ j - 1)
    have hq : 0 < q := by positivity
    have hpow : e ^ (2 ^ (j + 1) - 1) = e * q ^ 2 := by
      have : 2 ^ (j + 1) - 1 = 1 + (2 ^ j - 1) * 2 := by
        have := Nat.one_le_two_pow (n := j)
        rw [pow_succ]; omega
      rw [this, pow_add, pow_one, pow_mul]
    have n1 := W_nonneg he.le j (show 0 ≤ x * e / 2 * e ^ j by positivity)
    have n2 := W_nonneg he.le j (show 0 ≤ (1 + x * e) / 2 * e ^ j by positivity)
    have hKe : 0 ≤ K * e := by positivity
    calc 2 * W e j (x * e / 2 * e ^ j) * W e j ((1 + x * e) / 2 * e ^ j)
        ≤ 2 * (2 * (x * e / 2) * q * (1 + K * e)) * (2 * ((1 + x * e) / 2) * q * (1 + K * e)) := by
          gcongr
      _ = 2 * x * (e * q ^ 2) * ((1 + x * e) * (1 + K * e) ^ 2) := by ring
      _ ≤ 2 * x * (e * q ^ 2) * (1 + (2 * K + K ^ 2 + 2 * (1 + K) ^ 2) * e) := by
          gcongr
          have b1 : (1 + K * e) ^ 2 ≤ 1 + (2 * K + K ^ 2) * e := by
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) he.le) (sub_nonneg.2 he1)]
          have b2 : (1 + K * e) ^ 2 ≤ (1 + K) ^ 2 := by
            have : K * e ≤ K := by nlinarith
            gcongr
          have b3 : x * e * (1 + K * e) ^ 2 ≤ 2 * e * (1 + K) ^ 2 := by gcongr
          nlinarith
      _ = _ := by rw [hpow]

end Uncontract
