import Helpers.Rank

/-!
# Conditioning on the number of early labels

Marks with the probability `1 - exp (-κ)` are compared with marks with the probability
`1 - exp (-(1 + ε) κ)`. On the sets with a typical number of marks the change of the law costs
`κ * ε ^ 2 / 2` for a label. The other sets are rare.
-/

namespace Helpers

open Finset Transversals Real

variable {V : Type} [Fintype V] [DecidableEq V]

theorem bern_pow (p : ℝ) (P : Finset V) :
    bern p P = p ^ #P * (1 - p) ^ (Fintype.card V - #P) := by
  rw [Palette.bern_eq, prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext v; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
    congr 2; ext v; simp

/-- `z - z ^ 2 / 2 ≤ log (1 + z)`. -/
theorem log_ge {z : ℝ} (hz : 0 ≤ z) : z - z ^ 2 / 2 ≤ log (1 + z) := by
  have h1 := le_log_one_add_of_nonneg hz
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hz 3]

/-- The change of the law. -/
theorem bern_tilt {κ ε a : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε) (ha : 0 ≤ a) {P : Finset V}
    (hP : Fintype.card V * (1 - exp (-κ)) - a ≤ #P) :
    bern (1 - exp (-κ)) P ≤
      exp (Fintype.card V * (κ * ε ^ 2 / 2) + a * (ε + ε * κ)) *
        bern (1 - exp (-((1 + ε) * κ))) P := by
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-κ) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * κ := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ exp_pos _
  have q1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have e1 : exp (-((1 + ε) * κ)) = q * exp (-δ) := by
    rw [hq, hδ, ← exp_add]; congr 1; ring
  have r0 := exp_pos (-δ)
  have r1 : exp (-δ) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by linarith)
  have p0 : 0 < 1 - q := by linarith
  -- the increase of the probability
  obtain ⟨z, hz⟩ : ∃ z, z = q * (1 - exp (-δ)) / (1 - q) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (mul_nonneg q0.le (by linarith)) p0.le
  have pz : (1 - q) * z = q * (1 - exp (-δ)) := by rw [hz]; field_simp
  have e2 : 1 - q * exp (-δ) = (1 - q) * (1 + z) := by linarith
  have up : 1 - exp (-δ) ≤ δ := by linarith [add_one_le_exp (-δ)]
  have low : δ - δ ^ 2 / 2 ≤ 1 - exp (-δ) := by
    have h1 := quadratic_le_exp_of_nonneg δ0
    have h2 : exp (-δ) * exp δ = 1 := by rw [← exp_add]; simp
    have h3 : 0 ≤ 1 - δ + δ ^ 2 / 2 := by nlinarith [sq_nonneg (δ - 1)]
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 1 ≤ (1 - δ + δ ^ 2 / 2) * exp δ := by nlinarith [sq_nonneg (δ ^ 2)]
    have h6 := mul_le_mul_of_nonneg_right h5 r0.le
    have h7 : (1 - δ + δ ^ 2 / 2) * exp δ * exp (-δ) = 1 - δ + δ ^ 2 / 2 := by
      rw [mul_assoc, mul_comm (exp δ), h2, mul_one]
    linarith
  -- `κ q ≤ 1 - q`
  have kq : κ * q ≤ 1 - q := by
    have h1 := add_one_le_exp κ
    have h2 : q * exp κ = 1 := by rw [hq, ← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h1 q0.le]
  have zε : z ≤ ε := by
    rw [hz, div_le_iff₀ p0]
    calc
      _ ≤ q * δ := mul_le_mul_of_nonneg_left up q0.le
      _ = ε * (κ * q) := by rw [hδ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left kq hε
  have L1 : log (1 + z) ≤ ε := by
    have := log_le_sub_one_of_pos (by linarith : 0 < 1 + z)
    linarith
  have L0 := log_ge z0
  have L2 : 0 ≤ log (1 + z) := log_nonneg (by linarith)
  -- the divergence of one mark
  have kl : q * δ - (1 - q) * log (1 + z) ≤ κ * ε ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left L0 p0.le
    have h2 : (1 - q) * (z - z ^ 2 / 2) = q * (1 - exp (-δ)) * (1 - z / 2) := by
      rw [← pz]; ring
    have h3 : q * (1 - exp (-δ)) * z ≤ q * δ * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up q0.le) z0
    have h4 := mul_le_mul_of_nonneg_left low q0.le
    have h5 : q * δ * z + q * δ ^ 2 ≤ κ * ε ^ 2 := by
      have h6 : (1 - q) * (z + δ) ≤ ε * κ := by
        have h8 := mul_le_mul_of_nonneg_left up q0.le
        rw [mul_add, pz, ← hδ]
        linarith
      have h7 : q * δ * (z + δ) * (1 - q) ≤ κ * ε ^ 2 * (1 - q) := by
        calc
          _ = q * δ * ((1 - q) * (z + δ)) := by ring
          _ ≤ q * δ * (ε * κ) := by gcongr
          _ = κ * ε ^ 2 * (κ * q) := by rw [hδ]; ring
          _ ≤ _ := by gcongr
      have := le_of_mul_le_mul_right h7 p0
      linarith
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = #P := ⟨_, rfl⟩
  have hmN : m ≤ N := by rw [hm, hN]; exact card_le_univ P
  rw [bern_pow, bern_pow, e1, ← hq, ← hN, ← hm, e2, sub_sub_cancel]
  rw [← hq, ← hN, ← hm] at hP
  have e3 : 1 - (1 - q) * (1 + z) = q * exp (-δ) := by linarith
  rw [e3, mul_pow, mul_pow q]
  have e4 : (1 + z) ^ m = exp (m * log (1 + z)) := by rw [exp_nat_mul, exp_log (by linarith)]
  have e5 : exp (-δ) ^ (N - m) = exp (((N : ℝ) - m) * -δ) := by
    rw [← exp_nat_mul, Nat.cast_sub hmN]
  rw [e4, e5]
  have key : (1 : ℝ) ≤ exp (N * (κ * ε ^ 2 / 2) + a * (ε + ε * κ)) *
      (exp (m * log (1 + z)) * exp (((N : ℝ) - m) * -δ)) := by
    rw [← exp_add, ← exp_add, one_le_exp_iff]
    have h1 := mul_le_mul_of_nonneg_right hP (add_nonneg L2 δ0)
    have h2 := mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg (α := ℝ) N)
    have h3 := mul_le_mul_of_nonneg_left L1 ha
    rw [← hδ]
    nlinarith
  have h0 : 0 ≤ (1 - q) ^ m * q ^ (N - m) := by positivity
  have := mul_le_mul_of_nonneg_left key h0
  linarith

/-- Few marks are rare. -/
theorem bern_few {p a θ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hθ : 0 ≤ θ) :
    ∑ P : Finset V with (#P : ℝ) < Fintype.card V * p - a, bern p P ≤
      exp (Fintype.card V * (θ ^ 2 / 2) - θ * a) := by
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  have e1 : ∑ P : Finset V, bern p P * exp (-θ) ^ #P = (p * exp (-θ) + (1 - p)) ^ N := by
    have := sum_pow_mul_eq_add_pow (p * exp (-θ)) (1 - p) (univ : Finset V)
    rw [powerset_univ, card_univ, ← hN] at this
    rw [← this]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [bern_pow, mul_pow, hN]
    ring
  have low : exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 := by
    have h1 := quadratic_le_exp_of_nonneg hθ
    have h2 : exp (-θ) * exp θ = 1 := by rw [← exp_add]; simp
    have h3 : 0 ≤ 1 - θ + θ ^ 2 / 2 := by nlinarith [sq_nonneg (θ - 1)]
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 1 ≤ (1 - θ + θ ^ 2 / 2) * exp θ := by nlinarith [sq_nonneg (θ ^ 2)]
    have h6 := mul_le_mul_of_nonneg_right h5 (exp_pos (-θ)).le
    have h7 : (1 - θ + θ ^ 2 / 2) * exp θ * exp (-θ) = 1 - θ + θ ^ 2 / 2 := by
      rw [mul_assoc, mul_comm (exp θ), h2, mul_one]
    linarith
  have e2 : p * exp (-θ) + (1 - p) ≤ exp (-(p * θ) + θ ^ 2 / 2) := by
    refine le_trans ?_ (add_one_le_exp _)
    have a1 := mul_le_mul_of_nonneg_left low h0
    have a2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ θ ^ 2 / 2)
    linarith
  calc
    _ ≤ ∑ P : Finset V, exp (θ * (N * p - a)) * (bern p P * exp (-θ) ^ #P) := by
      rw [sum_filter]
      refine sum_le_sum fun P _ ↦ ?_
      have b0 := bern_nonneg h0 h1 P
      split_ifs with h
      · rw [← exp_nat_mul]
        have : 1 ≤ exp (θ * (N * p - a)) * exp (#P * -θ) := by
          rw [← exp_add, one_le_exp_iff, hN]
          nlinarith [mul_le_mul_of_nonneg_left h.le hθ]
        nlinarith [mul_le_mul_of_nonneg_left this b0]
      · positivity
    _ = exp (θ * (N * p - a)) * (p * exp (-θ) + (1 - p)) ^ N := by rw [← mul_sum, e1]
    _ ≤ exp (θ * (N * p - a)) * exp (-(p * θ) + θ ^ 2 / 2) ^ N := by
      have : 0 ≤ p * exp (-θ) + (1 - p) := add_nonneg (by positivity) (by linarith)
      gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add, hN]
      congr 1
      ring

end Helpers
