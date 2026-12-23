module

public import ClearSets.FourRows.Bound
import ClearSets.FourRows.Data.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four rows without conflict

One label is drawn from each of `n ≥ 28` rows, and `u` is the number of rows whose label has no
conflict. By `le_expect` the mean of `u.choose 4` is at least `n.choose 4 / 16`.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {S : System I V}

/-- **The mean of the goal.** -/
lemma first_goal (hI : 28 ≤ Fintype.card I) (half : Half S) :
    0 ≤ first S fun (_ : Fin 8 ↪ I) x ↦ 16 * (((Fintype.card I : ℝ) - ∑ i, hits S x i) *
      (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i) *
      (Fintype.card I - 3 - ∑ i, hits S x i)) - 4 * Fintype.card I *
        ((∑ i, hits S x i * (hits S x i - 1)) * (Fintype.card I - 2 * ∑ i, hits S x i) ^ 2) +
      -((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2) *
        (Fintype.card I - 3)) := by
  let t : ℝ := (Fintype.card I - 28 : ℕ)
  have ht : (Fintype.card I : ℝ) = 28 + t := by
    simp only [t]; rw [Nat.cast_sub hI]; push_cast; ring
  have hn : Size.Fits S 8 t large := ⟨by simp [ht], rfl, le_rfl⟩
  have total : 0 ≤ S.mean fun _ (y : Place 8 → V) ↦ eval S t Sum.blocks.flatten y := by
    have h := Sum.checks
    generalize Sum.blocks = blocks at h
    induction blocks with
    | nil => simp [eval, System.mean, System.label, expect]
    | cons p l ih =>
      simp only [List.flatten_cons, eval_append, S.mean_add]
      obtain ⟨terms, perms, word, hp⟩ := h p List.mem_cons_self
      exact add_nonneg (mean_goal_nonneg hn (by omega) (Nat.cast_nonneg _) half hp)
        (ih fun p h1 ↦ h p (.tail _ h1))
  have h0 := (isMean_mean S).eval_eq_zero (S := S) (t := t) le_rfl Sum.check
  simp only [eval_append, eval_smul, Coeff.eval_singleton, S.mean_add, S.mean_mul_left] at h0
  have h1 : 0 ≤ S.mean fun _ (y : Place 8 → V) ↦ eval S t (Goal.goal Sum.factor) y := by
    push_cast at h0
    linarith
  rw [mean_eq_first (by decide +kernel)] at h1
  have one := first_eq_of_cancels (S := S) (t := t) (K := 8) le_rfl Goal.Third.check
    fun x ↦ (Fintype.card I - (3 : ℕ) - (1 : ℕ) * ∑ i, hits S x i) * 1
  rw [← first_lower hn (r := 6) (p := Goal.third) (by norm_num) (by decide +kernel)
      fun _ ↦ 1,
    first_lower hn (r := 4) (by norm_num) (by decide +kernel),
    first_lower hn (r := 2) (by norm_num) (by decide +kernel),
    first_lower hn (r := 0) (by norm_num) (by decide +kernel)] at one
  have two := first_eq_of_cancels (S := S) (t := t) (K := 8) le_rfl Goal.TwoAt.check
    fun x ↦ (Fintype.card I - (0 : ℕ) - (2 : ℕ) * ∑ i, hits S x i) * 1
  rw [← first_lower hn (r := 5) (p := Goal.twoAt) (by norm_num) (by decide +kernel)
      fun _ ↦ 1,
    first_lower hn (r := 3) (by norm_num) (by decide +kernel),
    first_pairs hn (by norm_num)] at two
  simp only [mul_one, eval_const, Coeff.eval_singleton, Int.cast_one, one_mul] at one two
  have minus : (large.minus 0).eval t = Fintype.card I := by
    rw [ht]
    simp [Size.minus, Coeff.eval]
  have fall : (∏ r ∈ range 4, ((large.n₀ : ℝ) + large.d * t - r)) =
      (Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2) *
        (Fintype.card I - 3) := by
    rw [← hn.1]
    simp [prod_range_succ]
  have hc : (0 : ℝ) < Sum.factor := by
    have : 0 < Sum.factor := by decide +kernel
    exact_mod_cast this
  refine nonneg_of_mul_nonneg_right (h1.trans_eq ?_) hc
  simp only [Goal.goal, eval_append, eval_smul, first_add, first_mul_left, ← one, ← two,
    eval_const, Coeff.eval_mul, Coeff.eval_falling, Coeff.eval_singleton, minus, fall]
  simp only [← first_mul_left, ← first_add]
  refine congrArg _ (funext fun _ ↦ funext fun x ↦ ?_)
  push_cast
  ring

/-- **Four rows without conflict.** -/
theorem le_expect (half : Half S) (hI : 28 ≤ Fintype.card I) :
    ((Fintype.card I).choose 4 : ℝ) / 16 ≤ expect S.prob fun x ↦ ((free S x).choose 4 : ℝ) := by
  have four (u : ℕ) : (u.choose 4 : ℝ) = 1 / 24 * quadruples u := by
    have h := Nat.descFactorial_eq_factorial_mul_choose u 4
    have e : u.descFactorial 4 = quadruples u := by
      simp only [Nat.descFactorial, quadruples, Nat.sub_zero]
      ring
    rw [e] at h
    rw [h]
    push_cast [Nat.factorial]
    ring
  simp only [four, expect_mul_left]
  suffices (quadruples (Fintype.card I) : ℝ) / 16 ≤
      expect S.prob fun x ↦ (quadruples (free S x) : ℝ) by linarith
  obtain ⟨N, hN, e⟩ := first_const (S := S) (K := 8) fun x ↦
    16 * (quadruples (free S x) : ℝ) + -quadruples (Fintype.card I)
  have h1 := (first_goal hI half).trans (sum_le_sum fun f _ ↦ expect_mono S fun x ↦
    add_le_add_left (quadruples_ge (by omega) x rfl rfl) _)
  rw [← cast_quadruples] at h1
  have h2 := nonneg_of_mul_nonneg_right (h1.trans_eq e) (hN (by omega))
  rw [expect_add, expect_mul_left, expect_const] at h2
  linarith

end ClearSets.FourRows
