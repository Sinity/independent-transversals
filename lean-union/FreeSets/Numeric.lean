module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inequality in one variable

Here `t` is the total mass of conflicts, `main n t` is the bound for equal variances, and
`target n` is its value at `t = n - 1`.
-/

@[expose] public section

namespace FreeSets

/-- The value for `n` equal classes. -/
noncomputable def target (n : ℝ) : ℝ :=
  n * (n - 1) * (n - 2) * (n - 3) * ((n - 1) * (n - 2) * (n - 3) / n ^ 3)

/-- The bound without the variance and the slack terms. -/
noncomputable def main (n t : ℝ) : ℝ :=
  n * (n - 1) * (n - 2) * (n - 3) - (6 * n ^ 2 - 22 * n + 21 + 9 / n - 6 / n ^ 2) * t +
    (19 - 42 / n + 12 / n ^ 2 + 6 / (n * (n - 1))) * t ^ 2 -
    15 * (n - 2) / (n - 1) * t ^ 3 / n ^ 2

/-- The factor of the variance. -/
noncomputable def factor (n t : ℝ) : ℝ :=
  16 * n - 42 + 12 / n + 6 / (n - 1) - 15 * (n - 2) / (n - 1) * (1 + 2 * t / n)

/-- **At least six rows.** -/
theorem target_lt_main {n t : ℝ} (hn : 6 ≤ n) (ht : t < n - 1) : target n < main n t := by
  have h0 : 0 < n := by linarith
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 ≤ n - 6 := by linarith
  have h3 : 0 < n - 1 - t := by linarith
  have key : main n t - target n = (n - 1 - t) *
      ((6 * (n - 6) ^ 4 + 84 * (n - 6) ^ 3 + 404 * (n - 6) ^ 2 + 714 * (n - 6) + 216) / n ^ 2 +
        (n - 1 - t) * ((n * (19 * n - 87) + 102) / n ^ 2 + 6 / (n * (n - 1)) +
          15 * (n - 2) / (n ^ 2 * (n - 1)) * (n - 1 - t))) := by
    unfold main target
    field_simp
    ring
  have h4 : 0 < 19 * n - 87 := by linarith
  have h5 : 0 < n - 2 := by linarith
  have : 0 < main n t - target n := by
    rw [key]
    positivity
  linarith

lemma main_eq {n : ℝ} (hn : 5 ≤ n) : main n (n - 1) = target n := by
  have h0 : n ≠ 0 := by linarith
  have h1 : n - 1 ≠ 0 := by linarith
  unfold main target
  field_simp
  ring

lemma factor_pos {n t : ℝ} (hn : 5 ≤ n) (ht : t ≤ n - 1) : 0 < factor n t := by
  have h0 : 0 < n := by linarith
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  have key : factor n t = ((n - 5) * (16 * n ^ 2 - 23 * n + 65) + 253) / (n * (n - 1)) +
      30 * (n - 2) / (n * (n - 1)) * (n - 1 - t) := by
    unfold factor
    field_simp
    ring
  have h3 : 0 ≤ n - 5 := by linarith
  have h4 : 0 ≤ n - 1 - t := by linarith
  have h5 : 0 < 16 * n ^ 2 - 23 * n + 65 := by nlinarith
  rw [key]
  positivity

/-- **Five rows.** `V` is the variance, `J` and `F` measure how unevenly the conflicts of the labels
are spread, and `U` and `P` are slack terms. -/
theorem five {t V J F U P : ℝ} (h0 : 0 ≤ t) (h4 : t ≤ 4) (hV : 0 ≤ V) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (rel : t * (4 - t) = 5 * V + 4 * U + 4 * P + 4 * J)
    (cut : 5 / 2 < t → (t - 5 / 2) ^ 2 * J ≤ 2 * (t - 5 / 2) ^ 2 * F + 25 / 36 * V) :
    target 5 ≤ main 5 t + factor 5 t * V + 15 * F + 16 * U + 12 * P ∧
      (target 5 = main 5 t + factor 5 t * V + 15 * F + 16 * U + 12 * P → t = 4) := by
  have key : main 5 t - target 5 = (4 - t) * (9 / 20 * t ^ 2 - 479 / 50 * t + 606 / 25) := by
    unfold main target
    ring
  have hf : factor 5 t = 613 / 20 - 9 / 2 * t := by
    unfold factor
    ring
  have hfV : 0 ≤ factor 5 t * V := mul_nonneg (factor_pos le_rfl (by linarith)).le hV
  rcases eq_or_lt_of_le h4 with rfl | h4
  · refine ⟨?_, fun _ ↦ rfl⟩
    rw [sub_self, zero_mul] at key
    linarith
  suffices target 5 < main 5 t + factor 5 t * V + 15 * F + 16 * U + 12 * P from
    ⟨this.le, fun h ↦ absurd h this.ne⟩
  rcases lt_or_ge 0 (9 / 20 * t ^ 2 - 479 / 50 * t + 606 / 25) with hp | hp
  · have := mul_pos (sub_pos.mpr h4) hp
    linarith
  have ht : 29 / 10 < t := by
    by_contra h
    nlinarith
  obtain ⟨p, hpt⟩ : ∃ p, p = -(9 / 20 * t ^ 2 - 479 / 50 * t + 606 / 25) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have y0 : 0 < (t - 5 / 2) ^ 2 := by
    have : 0 < t - 5 / 2 := by linarith
    positivity
  have cut0 := cut (by linarith)
  have cut := mul_le_mul_of_nonneg_left cut0 hp0
  have cF : 0 < 15 * t - 8 * p := by nlinarith
  have cU : 0 < 4 * t - p := by nlinarith
  have cP : 0 < 3 * t - p := by nlinarith
  have cV : 0 < (t - 5 / 2) ^ 2 * (t * (613 / 20 - 9 / 2 * t) - 5 * p) - 25 / 9 * p := by
    obtain ⟨r, rfl⟩ : ∃ r, t = 4 - r := ⟨4 - t, by ring⟩
    have r0 : 0 < r := by linarith
    have r1 : r < 11 / 10 := by linarith
    have e : (4 - r - 5 / 2) ^ 2 * ((4 - r) * (613 / 20 - 9 / 2 * (4 - r)) - 5 * p) - 25 / 9 * p =
        3121 / 180 + r * (34073 / 720 - 7469 / 80 * r + 42 * r ^ 2 - 9 / 4 * r ^ 3) := by
      rw [hpt]
      ring
    have h1 : -8 < 34073 / 720 - 7469 / 80 * r + 42 * r ^ 2 - 9 / 4 * r ^ 3 := by
      have : r ^ 3 ≤ 11 / 10 * r ^ 2 := by nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg (r - 11 / 10)]
    rw [e]
    nlinarith
  have hsum : (t - 5 / 2) ^ 2 * (t * (main 5 t + factor 5 t * V + 15 * F + 16 * U + 12 * P -
      target 5)) =
      ((t - 5 / 2) ^ 2 * (t * (613 / 20 - 9 / 2 * t) - 5 * p) - 25 / 9 * p) * V +
        (t - 5 / 2) ^ 2 * ((15 * t - 8 * p) * F + 4 * (4 * t - p) * U + 4 * (3 * t - p) * P) +
        4 * (p * (2 * (t - 5 / 2) ^ 2 * F + 25 / 36 * V) - p * ((t - 5 / 2) ^ 2 * J)) := by
    rw [hf, show main 5 t + (613 / 20 - 9 / 2 * t) * V + 15 * F + 16 * U + 12 * P - target 5 =
      (main 5 t - target 5) + ((613 / 20 - 9 / 2 * t) * V + 15 * F + 16 * U + 12 * P) by ring, key,
      show 9 / 20 * t ^ 2 - 479 / 50 * t + 606 / 25 = -p by rw [hpt]; ring]
    linear_combination (-(t - 5 / 2) ^ 2 * p) * rel
  have t0 : 0 < t := by linarith
  by_contra h
  have h1 : (t - 5 / 2) ^ 2 * (t * (main 5 t + factor 5 t * V + 15 * F + 16 * U + 12 * P -
      target 5)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos y0.le (mul_nonpos_of_nonneg_of_nonpos t0.le (by linarith))
  rw [hsum] at h1
  have a1 := mul_nonneg cV.le hV
  have a2 := mul_nonneg cF.le hF
  have a3 := mul_nonneg cU.le hU
  have a4 := mul_nonneg cP.le hP
  have a5 : 0 ≤ (t - 5 / 2) ^ 2 *
      ((15 * t - 8 * p) * F + 4 * (4 * t - p) * U + 4 * (3 * t - p) * P) :=
    mul_nonneg y0.le (by linarith)
  have b1 : V = 0 := by
    refine le_antisymm ?_ hV
    by_contra hV'
    have := mul_pos cV (not_le.mp hV')
    linarith
  have b2 : (15 * t - 8 * p) * F + 4 * (4 * t - p) * U + 4 * (3 * t - p) * P = 0 := by
    refine le_antisymm ?_ (by linarith)
    by_contra h'
    have := mul_pos y0 (not_le.mp h')
    linarith
  have b3 : F = 0 := (mul_eq_zero.mp (by linarith : (15 * t - 8 * p) * F = 0)).resolve_left cF.ne'
  have b4 : U = 0 := (mul_eq_zero.mp (by linarith : (4 * t - p) * U = 0)).resolve_left cU.ne'
  have b5 : P = 0 := (mul_eq_zero.mp (by linarith : (3 * t - p) * P = 0)).resolve_left cP.ne'
  subst b1 b3 b4 b5
  have hJ : 0 < J := by nlinarith
  have := mul_pos y0 hJ
  linarith

end FreeSets
