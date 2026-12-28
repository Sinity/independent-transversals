-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import DenseLinks.Stationary

namespace ProjectionSplit
open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A submeasure of mass 1/2 between an external part and the available part. -/
theorem fill (lo hi : X → ℝ) (le : ∀ i, lo i ≤ hi i)
    (low : ∑ i, lo i ≤ 1 / 2) (high : 1 / 2 ≤ ∑ i, hi i) :
    ∃ r : X → ℝ, (∀ i, lo i ≤ r i) ∧ (∀ i, r i ≤ hi i) ∧ ∑ i, r i = 1 / 2 := by
  rcases low.eq_or_lt with he | hl
  · exact ⟨lo, fun _ => le_rfl, le, he⟩
  let t := (1 / 2 - ∑ i, lo i) / ((∑ i, hi i) - ∑ i, lo i)
  have hd : 0 < (∑ i, hi i) - ∑ i, lo i := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨fun i => lo i + t * (hi i - lo i), fun i => ?_, fun i => ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (le i)))
  · nlinarith [le i]
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    dsimp [t]
    rw [div_mul_cancel₀ _ hd.ne']
    ring

omit [Fintype Y] in
/-- R y x is the *mass* at x in the half retained against y. -/
theorem half (μ : X → ℝ) (U : X → Prop) [DecidablePred U] (ok : X → Y → Prop)
    [∀ x y, Decidable (ok x y)] (hμ : ∀ x, 0 < μ x)
    (hU : ∑ x, (if U x then μ x else 0) ≤ 1 / 2)
    (free : ∀ x y, U x → ok x y)
    (mass : ∀ y, 1 / 2 ≤ ∑ x, if ok x y then μ x else 0) :
    ∃ R : Y → X → ℝ, (∀ y x, 0 ≤ R y x) ∧ (∀ y x, R y x ≤ μ x) ∧
      (∀ y, ∑ x, R y x = 1 / 2) ∧ (∀ y x, U x → R y x = μ x) ∧
      ∀ y x, ¬ ok x y → R y x = 0 := by
  let lo x := if U x then μ x else 0
  let hi y x := if ok x y then μ x else 0
  have hlo : ∀ x, 0 ≤ lo x := by intro x; unfold lo; split <;> simp [(hμ x).le]
  have hhi : ∀ y x, hi y x ≤ μ x := by intro y x; unfold hi; split <;> simp [(hμ x).le]
  have comp : ∀ y x, lo x ≤ hi y x := by
    intro y x
    by_cases h : U x
    · simp [lo, hi, h, free x y h]
    · simp [lo, hi, h]; split <;> simp [(hμ x).le]
  choose R lb ub total using fun y => fill lo (hi y) (comp y) hU (mass y)
  have nonneg y x := (hlo x).trans (lb y x)
  have cap y x := (ub y x).trans (hhi y x)
  refine ⟨R, nonneg, cap, total, fun y x h => le_antisymm (cap y x) ?_,
    fun y x h => le_antisymm ?_ (nonneg y x)⟩
  · simpa [lo, h] using lb y x
  · simpa [hi, h] using ub y x

/-- Two alternating finite Markov transitions. -/
theorem stationary [Nonempty X] (K : X → Y → ℝ) (L : Y → X → ℝ)
    (k0 : ∀ x y, 0 ≤ K x y) (l0 : ∀ y x, 0 ≤ L y x)
    (k1 : ∀ x, ∑ y, K x y = 1) (l1 : ∀ y, ∑ x, L y x = 1) :
    ∃ (a : X → ℝ) (b : Y → ℝ), (∀ x, 0 ≤ a x) ∧ (∀ y, 0 ≤ b y) ∧
      ∑ x, a x = 1 ∧ ∑ y, b y = 1 ∧
      (∀ y, ∑ x, a x * K x y = b y) ∧ (∀ x, ∑ y, b y * L y x = a x) := by
  obtain ⟨a, a0, a1, inv⟩ := DenseLinks.exists_stationary
    (fun x z => ∑ y, K x y * L y z)
    (fun x z => sum_nonneg fun y _ => mul_nonneg (k0 x y) (l0 y z))
    (fun x => by rw [sum_comm]; simp only [← mul_sum, l1, mul_one, k1])
  refine ⟨a, fun y => ∑ x, a x * K x y, a0,
    fun y => sum_nonneg fun x _ => mul_nonneg (a0 x) (k0 x y), a1,
    ?_, fun _ => rfl, fun z => ?_⟩
  · rw [sum_comm]; simp only [← mul_sum, k1, mul_one, a1]
  · rw [← inv z]
    simp only [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

/-- The expected unconditional density under a half-law, before doubling. -/
theorem score (μ : X → ℝ) (ν b : Y → ℝ) (g f : X → Y → ℝ)
    (hp : ∀ x, 0 < μ x) (hq : ∀ y, 0 < ν y)
    (b1 : ∑ y, b y = 1) (cap : ∀ x y, g x y ≤ b y * μ x)
    (hf : ∀ x y, 0 ≤ f x y) (col : ∀ y, ∑ x, f x y = ν y) :
    ∑ x, ∑ y, g x y * f x y / (μ x * ν y) ≤ 1 := by
  rw [sum_comm, ← b1]
  refine sum_le_sum fun y _ => ?_
  calc
    _ ≤ ∑ x, b y * f x y / ν y := by
      refine sum_le_sum fun x _ => ?_
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cap x y) (hf x y)) (mul_pos (hp x) (hq y)).le)
      exact le_of_eq (by have := hp x; have := hq y; field_simp)
    _ = b y := by rw [← sum_div, ← mul_sum, col, mul_div_cancel_right₀ _ (hq y).ne']

/-- The two options are half-laws in probability masses. Each is legal,
uses external labels on at most its own side, and costs at most one.
On the exposed side the partner law is independent of the actual label. -/
theorem split_pair [Nonempty X] (μ : X → ℝ) (ν : Y → ℝ)
    (U : X → Prop) (V : Y → Prop) [DecidablePred U] [DecidablePred V]
    (ok : X → Y → Prop) [∀ x y, Decidable (ok x y)]
    (hp : ∀ x, 0 < μ x) (hq : ∀ y, 0 < ν y)
    (p1 : ∑ x, μ x = 1) (q1 : ∑ y, ν y = 1)
    (pu : ∑ x, (if U x then μ x else 0) ≤ 1 / 2)
    (qv : ∑ y, (if V y then ν y else 0) ≤ 1 / 2)
    (ux : ∀ x y, U x → ok x y) (vy : ∀ x y, V y → ok x y)
    (row : ∀ x, 1 / 2 ≤ ∑ y, if ok x y then ν y else 0)
    (col : ∀ y, 1 / 2 ≤ ∑ x, if ok x y then μ x else 0) :
    ∃ (g h : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ),
      (∀ x y, 0 ≤ g x y ∧ 0 ≤ h x y) ∧
      (∀ x y, ¬ ok x y → g x y = 0 ∧ h x y = 0) ∧
      (∀ x, ∑ y, (g x y + h x y) = μ x) ∧ (∀ y, ∑ x, (g x y + h x y) = ν y) ∧
      (∑ x, ∑ y, g x y) = 1/2 ∧ (∑ x, ∑ y, h x y) = 1/2 ∧
      (∀ x y, U x → g x y = b y * μ x ∧ h x y = 0) ∧
      (∀ x y, V y → h x y = a x * ν y ∧ g x y = 0) ∧
      (∀ x, 0 ≤ a x) ∧ (∀ y, 0 ≤ b y) ∧ ∑ x, a x = 1 ∧ ∑ y, b y = 1 ∧
      (∑ x, ∑ y, g x y * (g x y + h x y) / (μ x * ν y)) ≤ 1 ∧
      (∑ x, ∑ y, h x y * (g x y + h x y) / (μ x * ν y)) ≤ 1 := by
  obtain ⟨R, r0, rle, r1, ru, rok⟩ := half μ U ok hp pu ux col
  obtain ⟨S, s0, sle, s1, sv, sok⟩ := half ν V (fun y x => ok x y) hq qv
    (fun y x => vy x y) row
  let L y x := 2 * (μ x - R y x)
  let K x y := 2 * (ν y - S x y)
  have k0 x y : 0 ≤ K x y := mul_nonneg (by norm_num) (sub_nonneg.mpr (sle x y))
  have l0 y x : 0 ≤ L y x := mul_nonneg (by norm_num) (sub_nonneg.mpr (rle y x))
  have k1 x : ∑ y, K x y = 1 := by
    unfold K; rw [← mul_sum, sum_sub_distrib, q1, s1]; norm_num
  have l1 y : ∑ x, L y x = 1 := by
    unfold L; rw [← mul_sum, sum_sub_distrib, p1, r1]; norm_num
  obtain ⟨a,b,a0,b0,a1,b1,ab,ba⟩ := stationary K L k0 l0 k1 l1
  let g x y := b y * R y x
  let h x y := a x * S x y
  have g0 x y : 0 ≤ g x y := mul_nonneg (b0 y) (r0 y x)
  have h0 x y : 0 ≤ h x y := mul_nonneg (a0 x) (s0 x y)
  have gr x : ∑ y, (g x y + h x y) = μ x := by
    unfold g h
    rw [sum_add_distrib, ← mul_sum, s1]
    have eq : ∑ y, b y * (2 * (μ x - R y x)) = 2 * (μ x - ∑ y, b y * R y x) := by
      calc
        _ = ∑ y, 2 * (b y * μ x - b y * R y x) := sum_congr rfl fun y _ => by ring
        _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, b1, one_mul]
    exact (by have t := (ba x); change ∑ y, b y * (2 * (μ x - R y x)) = a x at t; linarith)
  have gc y : ∑ x, (g x y + h x y) = ν y := by
    unfold g h
    rw [sum_add_distrib, ← mul_sum, r1]
    have eq : ∑ x, a x * (2 * (ν y - S x y)) = 2 * (ν y - ∑ x, a x * S x y) := by
      calc
        _ = ∑ x, 2 * (a x * ν y - a x * S x y) := sum_congr rfl fun x _ => by ring
        _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, a1, one_mul]
    have t := ab y
    change ∑ x, a x * (2 * (ν y - S x y)) = b y at t
    linarith
  have f0 x y := add_nonneg (g0 x y) (h0 x y)
  refine ⟨g, h, a, b, fun x y => ⟨g0 x y, h0 x y⟩, ?_, gr, gc, ?_, ?_, ?_, ?_,
    a0, b0, a1, b1, ?_, ?_⟩
  · intro x y he; simp [g, h, rok y x he, sok x y he]
  · unfold g; rw [sum_comm]; simp only [← mul_sum, r1, ← sum_mul, b1, one_mul]
  · unfold h; simp only [← mul_sum, s1, ← sum_mul, a1, one_mul]
  · intro x y hu
    have ax : a x = 0 := by rw [← ba x]; simp [L, fun z => ru z x hu]
    simp [g, h, ru y x hu, ax]
  · intro x y hv
    have by0 : b y = 0 := by rw [← ab y]; simp [K, fun z => sv z y hv]
    simp [g, h, sv x y hv, by0]
  · exact score μ ν b g (fun x y => g x y + h x y) hp hq b1
      (fun x y => mul_le_mul_of_nonneg_left (rle y x) (b0 y)) f0 gc
  · rw [sum_comm]
    simpa only [mul_comm] using score ν μ a (fun y x => h x y)
      (fun y x => g x y + h x y) hq hp a1
      (fun y x => mul_le_mul_of_nonneg_left (sle x y) (a0 x))
      (fun y x => f0 x y) gr

end
end ProjectionSplit
