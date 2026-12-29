import Pointwise.RoundStep

/-!
# The numbers of one round

The bound after a round has the form `D / (L' g') * (A' g' / D) ^ m`. The bound before the round has
the same form with `g = ε (D / L) + (1 - ε) g'` and `A = (1 + 1000 ε²) A'`, for all `m ≥ 1` at once.
This replaces the functions `μ_m` of the paper: `ln (1 + u) / u` is the limit of `g`.
-/

namespace Pointwise
open Finset Function
noncomputable section

lemma pow_sub_mono {p b b' : ℝ} (p0 : 0 ≤ p) (b0 : 0 ≤ b) (h : b ≤ b') (m : ℕ) :
    (p + b) ^ m - b ^ m ≤ (p + b') ^ m - b' ^ m := by
  have h1 := (Commute.all (p + b') (p + b)).geom_sum₂_mul m
  have h2 := (Commute.all b' b).geom_sum₂_mul m
  have h3 : ∑ i ∈ range m, b' ^ i * b ^ (m - 1 - i)
      ≤ ∑ i ∈ range m, (p + b') ^ i * (p + b) ^ (m - 1 - i) := by
    refine sum_le_sum fun i _ => ?_
    have : 0 ≤ b' := b0.trans h
    gcongr <;> linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h)
  rw [h2] at h4
  have h5 : p + b' - (p + b) = b' - b := by ring
  rw [h5] at h1
  rw [h1] at h4
  linarith

lemma pow_sub_le {a t : ℝ} (a0 : 0 ≤ a) (t0 : 0 ≤ t) (n : ℕ) :
    (a + t) ^ (n + 1) - a ^ (n + 1) ≤ (n + 1) * t * (a + t) ^ n := by
  have h1 := (Commute.all (a + t) a).geom_sum₂_mul (n + 1)
  rw [← h1, show a + t - a = t by ring]
  have h2 : ∑ i ∈ range (n + 1), (a + t) ^ i * a ^ (n + 1 - 1 - i) ≤ (n + 1) * (a + t) ^ n := by
    calc _ ≤ ∑ _i ∈ range (n + 1), (a + t) ^ n := by
          refine sum_le_sum fun i hi => ?_
          have hi' := mem_range.1 hi
          calc _ ≤ (a + t) ^ i * (a + t) ^ (n + 1 - 1 - i) := by gcongr; linarith
            _ = _ := by rw [← pow_add]; congr 1; omega
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ (n + 1) * (a + t) ^ n * t := mul_le_mul_of_nonneg_right h2 t0
    _ = _ := by ring

/-- the inequality without the factors `A` and `q`: `r = D / L`, `a = (1 - ε) g'`, `t = ε r` -/
lemma core_num {ε r g' ρ X : ℝ} {n : ℕ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) (r0 : 0 < r) (hg : r ≤ g')
    (h1 : X * g' ≤ (1 + 820 * (n + 1) * ε ^ 2) * r) (h2 : ρ * g' ≤ (1 + 2 * ε) * r) :
    X * ((1 - ε) * g') ^ (n + 1) + ρ * (((1 - ε) * g' + ε * r) ^ (n + 1)
      - ((1 - ε) * g') ^ (n + 1) - (ε * r) ^ (n + 1)) + (ε * r) ^ (n + 1)
      ≤ (1 + 823 * ε ^ 2) ^ (n + 1) * (r * ((1 - ε) * g' + ε * r) ^ n) := by
  have g0 : 0 < g' := by linarith
  have ε20 := sq_nonneg ε
  set a := (1 - ε) * g' with ha
  set t := ε * r with ht
  set g := a + t with hgg
  have a0 : 0 ≤ a := mul_nonneg (by linarith) g0.le
  have t0 : 0 ≤ t := by positivity
  have gr : r ≤ g := by rw [hgg, ha, ht]; nlinarith
  have gg : g ≤ g' := by rw [hgg, ha, ht]; nlinarith
  have ag : a ≤ g := by linarith
  have g1 : 0 < g := by linarith
  have bern : 1 + (n + 1) * (823 * ε ^ 2) ≤ (1 + 823 * ε ^ 2) ^ (n + 1) := by
    have := one_add_mul_le_pow (a := 823 * ε ^ 2) (by linarith) (n + 1)
    push_cast at this; exact this
  have pn : 0 ≤ g ^ n := by positivity
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bern (mul_nonneg r0.le pn))
  -- first term
  have k1 : X * a ^ (n + 1) ≤ (1 + 820 * (n + 1) * ε ^ 2) * r * (1 - ε) * a ^ n := by
    calc _ = X * g' * ((1 - ε) * a ^ n) := by rw [pow_succ]; nth_rewrite 2 [ha]; ring
      _ ≤ (1 + 820 * (n + 1) * ε ^ 2) * r * ((1 - ε) * a ^ n) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (pow_nonneg a0 n))
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one] at k1 ⊢
    have e : ρ * (g - a - t) = 0 := by rw [hgg]; ring
    rw [e, ht]
    nlinarith [mul_nonneg r0.le ε20, mul_nonneg (mul_nonneg r0.le ε20) ε0.le]
  · -- the middle terms
    have m0 : 0 ≤ g ^ (n + 1) - a ^ (n + 1) - t ^ (n + 1) := by
      have := pow_sub_mono a0 le_rfl t0 (n + 1)
      rw [zero_pow (by omega), add_zero] at this
      linarith
    have m1 := pow_sub_le a0 t0 n
    rw [← hgg] at m1
    have tn : t ^ (n + 1) ≤ ε ^ 2 * (r * g ^ n) := by
      have h3 : t ≤ ε * g := mul_le_mul_of_nonneg_left gr ε0.le
      calc t ^ (n + 1) = t * t ^ n := by ring
        _ ≤ t * (ε * g) ^ n := by gcongr
        _ = t * g ^ n * ε ^ n := by rw [mul_pow]; ring
        _ ≤ t * g ^ n * ε := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ε ^ n ≤ ε ^ 1 := pow_le_pow_of_le_one ε0.le (by linarith) hn
              _ = ε := pow_one ε
        _ = _ := by rw [ht]; ring
    -- divide by g'
    set Y := g ^ (n + 1) - a ^ (n + 1) - t ^ (n + 1) with hY
    have k2 : ρ * Y ≤ (1 + 2 * ε) * (r * Y / g') := by
      rw [← mul_div_assoc, le_div_iff₀ g0]
      calc _ = ρ * g' * Y := by ring
        _ ≤ (1 + 2 * ε) * r * Y := mul_le_mul_of_nonneg_right h2 m0
        _ = _ := by ring
    have k3 : r * Y / g' ≤ (n + 1) * ε * (r * g ^ n) := by
      rw [div_le_iff₀ g0]
      have : Y ≤ (n + 1) * t * g ^ n := by have := pow_nonneg t0 (n + 1); linarith
      calc _ ≤ r * ((n + 1) * t * g ^ n) := mul_le_mul_of_nonneg_left this r0.le
        _ = (n + 1) * ε * (r * g ^ n) * r := by rw [ht]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
    have k4 : r * (1 - ε) * a ^ n + r * Y / g' ≤ r * g ^ n := by
      have e1 : r * (1 - ε) * a ^ n = r * a ^ (n + 1) / g' := by
        rw [eq_div_iff g0.ne', pow_succ]; nth_rewrite 3 [ha]; ring
      rw [e1, ← add_div, div_le_iff₀ g0]
      have h3 : a ^ (n + 1) + Y ≤ g ^ n * g' := by
        have h4 : g ^ (n + 1) ≤ g ^ n * g' := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left gg pn
        have := pow_nonneg t0 (n + 1)
        linarith
      calc _ = r * (a ^ (n + 1) + Y) := by ring
        _ ≤ r * (g ^ n * g') := mul_le_mul_of_nonneg_left h3 r0.le
        _ = _ := by ring
    have k5 : r * (1 - ε) * a ^ n ≤ r * g ^ n := by
      have h3 : a ^ n ≤ g ^ n := pow_le_pow_left₀ a0 ag n
      have h4 := pow_nonneg a0 n
      calc _ = (1 - ε) * (r * a ^ n) := by ring
        _ ≤ 1 * (r * a ^ n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 r0.le
    have k6 : 820 * (n + 1) * ε ^ 2 * (r * (1 - ε) * a ^ n)
        ≤ 820 * (n + 1) * ε ^ 2 * (r * g ^ n) := mul_le_mul_of_nonneg_left k5 (by positivity)
    have k7 : 2 * ε * (r * Y / g') ≤ 2 * ε * ((n + 1) * ε * (r * g ^ n)) :=
      mul_le_mul_of_nonneg_left k3 (by linarith)
    have k8 : 0 ≤ n * (ε ^ 2 * (r * g ^ n)) := by positivity
    calc _ ≤ (1 + 820 * (n + 1) * ε ^ 2) * r * (1 - ε) * a ^ n
          + (1 + 2 * ε) * (r * Y / g') + ε ^ 2 * (r * g ^ n) := add_le_add (add_le_add k1 k2) tn
      _ = (r * (1 - ε) * a ^ n + r * Y / g') + 820 * (n + 1) * ε ^ 2 * (r * (1 - ε) * a ^ n)
          + 2 * ε * (r * Y / g') + ε ^ 2 * (r * g ^ n) := by ring
      _ ≤ r * g ^ n + 820 * (n + 1) * ε ^ 2 * (r * g ^ n)
          + 2 * ε * ((n + 1) * ε * (r * g ^ n)) + ε ^ 2 * (r * g ^ n) := by linarith
      _ ≤ _ := by linarith

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The bound of the round keeps its form. -/
lemma Rd.up_le (R : Rd ι α) {g' A : ℝ} (hg : R.D / R.L ≤ g') (A1 : 1 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    R.up' (R.D / (R.L' * g')) (A * g' / R.D) m
      ≤ R.D / (R.L * (R.ε * (R.D / R.L) + (1 - R.ε) * g'))
        * ((1 + 1000 * R.ε ^ 2) * A * (R.ε * (R.D / R.L) + (1 - R.ε) * g') / R.D) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have ε0 := R.ε0
  have ε1 := R.ε1
  have ε20 := sq_nonneg R.ε
  have L0 := R.L0
  have D0 := R.D0'
  have L'0 := R.L'_pos
  have x0 := R.x0
  have x1 := R.x_le
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have r0 : 0 < R.D / R.L := div_pos D0 L0
  have g0 : 0 < g' := by linarith
  set r := R.D / R.L with hr
  set t := R.ε * r with ht
  set a := (1 - R.ε) * g' with ha
  have a0 : 0 ≤ a := mul_nonneg (by linarith) g0.le
  have t0 : 0 ≤ t := by positivity
  have hL' : R.L * (1 - R.x - 800 * R.ε ^ 2) ≤ R.L' := by
    have := R.lam_le; unfold Rd.L'; linarith
  set v := 1 - R.x - 800 * R.ε ^ 2 with hv
  have hε := R.ε2
  have v1 : 1 - 9 / 5 * R.ε ≤ v := by rw [hv]; linarith
  have v0 : 0 < v := by linarith
  -- the two factors
  have f2 : R.D / (R.L' * g') * g' ≤ (1 + 2 * R.ε) * r := by
    have e : R.D / (R.L' * g') * g' = R.D / R.L' := by field_simp
    rw [e, hr, div_le_iff₀ L'0]
    calc R.D ≤ R.D * ((1 + 2 * R.ε) * v) := by
          refine le_mul_of_one_le_right D0.le ?_
          nlinarith
      _ = (1 + 2 * R.ε) * (R.D / R.L) * (R.L * v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by positivity)
  have f1 : (1 - R.x + ((n + 1 : ℕ) + 8) * R.ε ^ 2) * (R.D / (R.L' * g')) * g'
      ≤ (1 + 820 * (n + 1) * R.ε ^ 2) * r := by
    have e : (1 - R.x + ((n + 1 : ℕ) + 8) * R.ε ^ 2) * (R.D / (R.L' * g')) * g'
        = (1 - R.x + ((n + 1 : ℕ) + 8) * R.ε ^ 2) * (R.D / R.L') := by field_simp
    rw [e, hr, ← mul_div_assoc, div_le_iff₀ L'0]
    have h1 : 1 - R.x + ((n + 1 : ℕ) + 8) * R.ε ^ 2 ≤ (1 + 820 * (n + 1) * R.ε ^ 2) * v := by
      have h2 : 99 / 100 ≤ v := by linarith
      have h3 : 820 * (n + 1) * R.ε ^ 2 * (99 / 100) ≤ 820 * (n + 1) * R.ε ^ 2 * v :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      push_cast
      have h4 : 0 ≤ n * R.ε ^ 2 := mul_nonneg n0 ε20
      rw [hv] at h3 ⊢
      nlinarith
    calc _ ≤ (1 + 820 * (n + 1) * R.ε ^ 2) * v * R.D := mul_le_mul_of_nonneg_right h1 D0.le
      _ = (1 + 820 * (n + 1) * R.ε ^ 2) * (R.D / R.L) * (R.L * v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by positivity)
  have core := core_num (n := n) ε0 ε1 r0 hg f1 f2
  set ρ := R.D / (R.L' * g') with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  rw [← ha, ← ht] at core
  set X := 1 - R.x + ((n + 1 : ℕ) + 8) * R.ε ^ 2 with hX
  -- the factor A
  have AD : 0 < A / R.D := div_pos (by linarith) D0
  have e1 : (1 - R.ε) * (A * g' / R.D) = A / R.D * a := by rw [ha]; ring
  have e2 : R.ε / R.L = t / R.D := by rw [ht, hr]; field_simp
  have tA : t / R.D ≤ A / R.D * t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left t0 A1) D0.le
  have tD : 0 ≤ t / R.D := by positivity
  have h1 : R.up' ρ (A * g' / R.D) (n + 1) ≤ R.q ^ (n + 1) * ((A / R.D) ^ (n + 1)
      * (X * ρ * a ^ (n + 1) + ρ * ((a + t) ^ (n + 1) - a ^ (n + 1) - t ^ (n + 1))
        + t ^ (n + 1))) := by
    unfold Rd.up'
    rw [e1, e2, ← hX]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans R.q1) _)
    have h2 := pow_sub_mono (mul_nonneg AD.le a0) tD tA (n + 1)
    have h3 := pow_le_pow_left₀ tD tA (n + 1)
    have h4 := mul_le_mul_of_nonneg_left h2 ρ0
    have e3 : (A / R.D * a + A / R.D * t) ^ (n + 1) = (A / R.D) ^ (n + 1) * (a + t) ^ (n + 1) := by
      rw [← mul_pow]; ring
    rw [e3] at h4
    rw [mul_pow (A / R.D) t] at h3 h4
    rw [mul_pow (A / R.D) a]
    linarith
  refine h1.trans ?_
  have h2 : R.q * (1 + 823 * R.ε ^ 2) ≤ 1 + 1000 * R.ε ^ 2 := by
    have h3 := R.q_le
    have h4 := R.ε3
    nlinarith
  have q0 : 0 ≤ R.q := zero_le_one.trans R.q1
  have g1 : 0 < a + t := by have : 0 < t := by positivity
                            linarith
  calc _ ≤ R.q ^ (n + 1) * ((A / R.D) ^ (n + 1) * ((1 + 823 * R.ε ^ 2) ^ (n + 1)
        * (r * (a + t) ^ n))) := by gcongr
    _ = (R.q * (1 + 823 * R.ε ^ 2)) ^ (n + 1) * ((A / R.D) ^ (n + 1) * (r * (a + t) ^ n)) := by
        rw [mul_pow]; ring
    _ ≤ (1 + 1000 * R.ε ^ 2) ^ (n + 1) * ((A / R.D) ^ (n + 1) * (r * (a + t) ^ n)) := by
        gcongr
    _ = _ := by
        rw [add_comm t a, hr]
        have : (1 + 1000 * R.ε ^ 2) * A * (a + t) / R.D
            = (1 + 1000 * R.ε ^ 2) * (A / R.D) * (a + t) := by ring
        rw [this, mul_pow, mul_pow, pow_succ (a + t) n]
        field_simp

end
end Pointwise
