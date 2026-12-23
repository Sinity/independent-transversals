module

public import FreeSets.Pattern
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted sums over labels

`S.int f` is the sum of `f` over all labels with their weights, and `S.avg f c` is the part of this
sum that belongs to the row of the label `c`.
-/

@[expose] public section

open Finset

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] (S : System I L)

/-- The weighted sum over all labels. -/
def int (f : L → ℝ) : ℝ := ∑ x, S.w x * f x

/-- `1` for two labels in the same row, otherwise `0`. -/
def same (x y : L) : ℝ := S.s x y

/-- `1` for two labels in conflict, otherwise `0`. -/
noncomputable def con (x y : L) : ℝ := S.e x y

/-- The part of the sum of `f` in the row of `c`. -/
def avg (f : L → ℝ) (c : L) : ℝ := S.int fun d ↦ f d * S.same c d

variable {S} {f g : L → ℝ} {a b c : L}

lemma int_add : S.int (fun x ↦ f x + g x) = S.int f + S.int g := by
  simp only [int, mul_add, sum_add_distrib]

lemma int_sub : S.int (fun x ↦ f x - g x) = S.int f - S.int g := by
  simp only [int, mul_sub, sum_sub_distrib]

lemma int_mul (k : ℝ) : S.int (fun x ↦ k * f x) = k * S.int f := by
  simp only [int, mul_sum, mul_left_comm]

lemma int_mul_right (k : ℝ) : S.int (fun x ↦ f x * k) = S.int f * k := by
  simp only [mul_comm _ k, int_mul]

lemma int_comm (F : L → L → ℝ) :
    S.int (fun x ↦ S.int fun y ↦ F x y) = S.int fun y ↦ S.int fun x ↦ F x y := by
  simp only [int, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma int_congr (h : ∀ x, f x = g x) : S.int f = S.int g := by rw [funext h]

lemma int_mono (h : ∀ x, f x ≤ g x) : S.int f ≤ S.int g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (S.nonneg x)

lemma int_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ S.int f :=
  sum_nonneg fun x _ ↦ mul_nonneg (S.nonneg x) (h x)

lemma same_eq (x y : L) : S.same x y = 0 ∨ S.same x y = 1 := by
  rcases S.s_eq x y with h | h <;> simp [same, h]

lemma con_eq (x y : L) : S.con x y = 0 ∨ S.con x y = 1 := by
  rcases S.e_eq x y with h | h <;> simp [con, h]

lemma same_nonneg (x y : L) : 0 ≤ S.same x y := by
  rcases S.same_eq x y with h | h <;> simp [h]

lemma con_nonneg (x y : L) : 0 ≤ S.con x y := by
  rcases S.con_eq x y with h | h <;> simp [h]

lemma same_comm (x y : L) : S.same x y = S.same y x := by rw [same, s_comm, same]

lemma con_comm (x y : L) : S.con x y = S.con y x := by rw [con, e_comm, con]

lemma con_mul_same (x y : L) : S.con x y * S.same x y = 0 := by
  rcases S.s_eq x y with h | h
  · simp [same, h]
  · simp [con, S.e_eq_zero h]

lemma row_eq (h : S.same a b = 1) : S.row a = S.row b := by
  simpa [same, s] using h

lemma int_same (c : L) : S.int (S.same c) = 1 := by
  rw [← S.total (S.row c)]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : S.row c = S.row x <;> simp [same, s, h, eq_comm]

lemma int_same' (c : L) : S.int (fun x ↦ S.same x c) = 1 := by
  simp only [same_comm _ c, int_same]

variable [Fintype I]

lemma int_const (k : ℝ) : S.int (fun _ ↦ k) = Fintype.card I * k := by
  rw [int, ← sum_mul]
  congr 1
  rw [← card_univ, ← nsmul_one, ← sum_const, ← sum_congr rfl fun i _ ↦ S.total i, sum_comm]
  exact sum_congr rfl fun x _ ↦ by simp

omit [Fintype I]

/-! ### The parts in one row -/

lemma avg_congr (h : S.same a b = 1) (f : L → ℝ) : S.avg f a = S.avg f b := by
  simp only [avg, same, s, row_eq h]

lemma same_mul_avg (a b : L) (f : L → ℝ) :
    S.same a b * S.avg f a = S.same a b * S.avg f b := by
  rcases S.same_eq a b with h | h
  · simp [h]
  · rw [avg_congr h]

lemma avg_nonneg (h : ∀ x, 0 ≤ f x) (c : L) : 0 ≤ S.avg f c :=
  int_nonneg fun x ↦ mul_nonneg (h x) (S.same_nonneg c x)

lemma avg_mono (h : ∀ x, f x ≤ g x) (c : L) : S.avg f c ≤ S.avg g c :=
  int_mono fun x ↦ mul_le_mul_of_nonneg_right (h x) (S.same_nonneg c x)

lemma int_avg (f : L → ℝ) : S.int (S.avg f) = S.int f := by
  unfold avg
  rw [int_comm]
  exact int_congr fun x ↦ by rw [int_mul, int_same', mul_one]

lemma int_mul_avg (f g : L → ℝ) :
    S.int (fun c ↦ f c * S.avg g c) = S.int fun c ↦ S.avg f c * S.avg g c := by
  have h (c : L) : S.avg f c * S.avg g c = S.int fun d ↦ f d * (S.same c d * S.avg g d) := by
    conv_lhs => rw [avg, ← int_mul_right]
    refine int_congr fun d ↦ ?_
    rw [← same_mul_avg]
    ring
  rw [int_congr h, int_comm]
  refine int_congr fun d ↦ ?_
  rw [int_mul, int_mul_right, int_same', one_mul]

/-- `f` is zero in the row of `a`. -/
lemma avg_eq_zero (h : ∀ x, f x * S.same a x = 0) : S.avg f a = 0 := by
  simp [avg, h, int]

lemma avg_mul_same (h : ∀ x, f x * S.same a x = 0) (c : L) : S.avg f c * S.same a c = 0 := by
  rw [mul_comm, ← same_mul_avg, avg_eq_zero h, mul_zero]

variable [Fintype I]

/-- **Cauchy-Schwarz for the rows other than the row of `a`.** -/
lemma sq_int_le (h : ∀ x, f x * S.same a x = 0) (hn : 1 < Fintype.card I) :
    S.int f ^ 2 / (Fintype.card I - 1) ≤ S.int fun c ↦ S.avg f c ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card I - 1 := by
    have : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
    linarith
  set k := S.int f / (Fintype.card I - 1) with hk
  have h1 : 0 ≤ S.int fun c ↦ (1 - S.same a c) * (S.avg f c - k) ^ 2 := by
    refine int_nonneg fun c ↦ ?_
    rcases S.same_eq a c with h | h <;> simp [h, sq_nonneg]
  have h2 (c : L) : (1 - S.same a c) * (S.avg f c - k) ^ 2 =
      S.avg f c ^ 2 + (-2 * k) * S.avg f c + (k ^ 2 + -k ^ 2 * S.same a c) := by
    linear_combination (2 * k - S.avg f c) * avg_mul_same h c
  rw [int_congr h2, int_add, int_add, int_mul, int_avg, int_add, int_const, int_mul, int_same] at h1
  have h3 : S.int f = k * (Fintype.card I - 1) := by rw [hk]; field_simp
  rw [h3] at h1 ⊢
  have h4 : (k * (Fintype.card I - 1)) ^ 2 / (Fintype.card I - 1 : ℝ) =
      k ^ 2 * (Fintype.card I - 1) := by field_simp
  rw [h4]
  linarith

end FreeSets.System
