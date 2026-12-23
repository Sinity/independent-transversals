module

public import FreeSets.Equality
public import FreeSets.IdentityThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three rows

The bound for sets of three rows, for `n ≥ 4` rows, with the case of equality.
-/

@[expose] public section

open Finset

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] {S : System I L} [Fintype I]

local notation "n" => (Fintype.card I : ℝ)

/-- The identity for three labels, with all slack terms. -/
theorem sum4_free3_int : S.sum4 (fun p ↦ p.free3 * p.s03) = n * (n - 1) * (n - 2) -
    (3 * n - 4) * S.int S.deg + 4 * S.int (fun a ↦ S.deg a ^ 2) + 2 * S.gaps + 3 * S.lones := by
  have h1 : S.sum4 Pattern.counts3 = n * (n - 1) * (n - 2) - (3 * n - 4) * S.int S.deg +
      4 * S.int fun a ↦ S.deg a ^ 2 := by
    have h2 (a b c : L) : S.int (fun d ↦ (Pattern.counts3 (S.pattern a b c d) : ℝ)) =
        (n - 1) * S.same a b - S.con a b +
          ((2 - 2 * n) * S.same a b + (4 - 2 * n) * S.con a b) * S.same a c +
            4 * S.con a b * S.con a c := by
      refine (int_congr fun d ↦ ?_).trans ((int_last a b c
        (S.same a b - 2 * (S.same a b * S.same a c) - 2 * (S.con a b * S.same a c))
        (2 * (S.same a b * S.same a c) + 2 * (S.con a b * S.same a c) +
          2 * (S.con a b * S.con a c)) (2 * (S.con a b * S.same a c) + 2 * (S.con a b * S.con a c))
        (-S.same a b - S.con a b) 0 0).trans ?_)
      · simp only [Pattern.counts3, pattern, same, con]
        push_cast
        ring
      · ring
    have h3 (a b : L) : S.int (fun c ↦ (n - 1) * S.same a b - S.con a b +
        ((2 - 2 * n) * S.same a b + (4 - 2 * n) * S.con a b) * S.same a c +
          4 * S.con a b * S.con a c) =
        (n * (n - 3) + 2) * S.same a b + (4 - 3 * n + 4 * S.deg a) * S.con a b := by
      rw [int_add, int_add, int_const, int_mul, int_mul, int_same]
      change _ + _ * S.deg a = _
      ring
    have h4 (a : L) : S.int (fun b ↦ (n * (n - 3) + 2) * S.same a b +
        (4 - 3 * n + 4 * S.deg a) * S.con a b) =
        (n * (n - 3) + 2) + (4 - 3 * n) * S.deg a + 4 * S.deg a ^ 2 := by
      rw [int_add, int_mul, int_mul, int_same]
      change _ + _ * S.deg a = _
      ring
    rw [sum4_eq]
    simp only [h2, h3, h4]
    rw [int_add, int_add, int_const, int_mul, int_mul]
    change _ + _ * S.int S.deg + _ = _
    ring
  have h2 : S.sum4 Pattern.slack3 = 2 * S.gaps + 3 * S.lones := by
    have h3 (a b c : L) : S.int (fun d ↦ (Pattern.slack3 (S.pattern a b c d) : ℝ)) =
        S.con a b * (2 * (S.same a c - S.con a c - S.con b c + S.con a c * S.con b c) +
          3 * (S.con b c * (1 - S.same a c - S.con a c))) := by
      refine (int_congr fun d ↦ ?_).trans ((int_last a b c 0
        (2 * (S.con a b * (S.same a c - S.con a c - S.con b c + S.con a c * S.con b c)) +
          2 * (S.con a b * (S.con b c * (1 - S.same a c - S.con a c))))
        (S.con a b * (S.con b c * (1 - S.same a c - S.con a c))) 0 0 0).trans ?_)
      · simp only [Pattern.slack3, pattern, same, con]
        push_cast
        ring
      · ring
    rw [sum4_eq]
    have h4 (a b : L) : S.int (fun c ↦ S.con a b *
        (2 * (S.same a c - S.con a c - S.con b c + S.con a c * S.con b c) +
          3 * (S.con b c * (1 - S.same a c - S.con a c)))) =
        S.con a b * (2 * S.gap a b + 3 * S.lone a b) := by
      rw [int_mul, int_add, int_mul, int_mul]
      rfl
    simp only [h3, h4]
    change S.edges (fun a b ↦ 2 * S.gap a b + 3 * S.lone a b) = _
    rw [edges_add, edges_mul, edges_mul]
    rfl
  rw [sum4_free3, h1, h2]
  ring

/-- **The bound for three rows**, and what equality says about the slack terms. -/
theorem three_le (hS : S.Union) (hn : 4 ≤ Fintype.card I) :
    (n - 1) ^ 2 * ((n - 2) ^ 2 / n) ≤ S.sum4 (fun p ↦ p.free3 * p.s03) ∧
      (S.sum4 (fun p ↦ p.free3 * p.s03) = (n - 1) ^ 2 * ((n - 2) ^ 2 / n) →
        S.int S.deg = n - 1 ∧ S.variance = 0 ∧ S.gaps = 0 ∧ S.lones = 0) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < n := by linarith
  have ht := S.int_deg_le hS (by omega)
  have hV := S.variance_nonneg
  have hU := S.gaps_nonneg hS
  have hP := S.lones_nonneg
  have h1 := S.variance_eq (by omega)
  have key : S.sum4 (fun p ↦ p.free3 * p.s03) = (n - 1) ^ 2 * ((n - 2) ^ 2 / n) +
      (n - 1 - S.int S.deg) * ((n * (3 * (n - 4)) + 8) / n + 4 / n * (n - 1 - S.int S.deg)) +
      4 * S.variance + 2 * S.gaps + 3 * S.lones := by
    rw [sum4_free3_int, h1]
    field_simp
    ring
  have h2 : 0 < (n * (3 * (n - 4)) + 8) / n + 4 / n * (n - 1 - S.int S.deg) := by
    have h3 : 0 ≤ n - 4 := by linarith
    have h4 : 0 ≤ n - 1 - S.int S.deg := by linarith
    positivity
  have h3 := mul_nonneg (by linarith : 0 ≤ n - 1 - S.int S.deg) h2.le
  refine ⟨by linarith, fun h ↦ ⟨?_, by linarith, by linarith, by linarith⟩⟩
  have := (mul_eq_zero.mp (by linarith : (n - 1 - S.int S.deg) *
    ((n * (3 * (n - 4)) + 8) / n + 4 / n * (n - 1 - S.int S.deg)) = 0)).resolve_right h2.ne'
  linarith

/-- The number of choices of three labels for equal classes. -/
theorem Classes.three_eq (h : S.Classes) (hn : 0 < Fintype.card I) :
    S.sum4 (fun p ↦ p.free3 * p.s03) = (n - 1) ^ 2 * ((n - 2) ^ 2 / n) := by
  rw [← h.sum_three hn, System.sum4_eq]
  refine int_congr fun a ↦ int_congr fun b ↦ int_congr fun c ↦ ?_
  have e (d : L) : (((S.pattern a b c d).free3 * (S.pattern a b c d).s03 : ℤ) : ℝ) =
      S.apart a b * (S.apart a c * S.apart b c) * S.same a d := by
    simp only [Pattern.free3, pattern, apart, same, con]
    push_cast
    ring
  rw [int_congr e, int_mul, int_same, mul_one]

end FreeSets.System
