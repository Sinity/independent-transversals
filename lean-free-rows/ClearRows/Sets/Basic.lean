module

public import ClearRows.Systems.Conflicts
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The bound for sets of rows

* `Bound`: the mean number of sets of `m` clear rows is at least `n.choose m / 2 ^ m`,
  for every `m`.
* `Bound.of_lt`: it is enough to know this for `0 < m < n`.
-/

@[expose] public section

namespace ClearRows.Sets

open Finset

variable {I V : Type*} [Fintype I] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- It is impossible that all rows but one are clear. -/
lemma clear_add_one_ne (x : I → V) : clearRows G x + 1 ≠ Fintype.card I := by
  classical
  intro h
  have h1 := card_filter_add_card_filter_not (s := univ) fun i ↦ ∀ j, ¬ G.Adj (x i) (x j)
  rw [card_univ, ← h, clearRows, Nat.add_left_cancel_iff, card_eq_one] at h1
  obtain ⟨i, hi⟩ := h1
  have mem (j : I) : (¬ ∀ k, ¬ G.Adj (x j) (x k)) ↔ j = i := by
    simpa using congrArg (j ∈ ·) hi
  have := (mem i).mpr rfl
  push Not at this
  obtain ⟨j, hj⟩ := this
  have : j = i := (mem j).mp fun h ↦ h i hj.symm
  exact G.loopless.irrefl _ (this ▸ hj)

variable [DecidableEq I] [Fintype V] {w : I → V → ℝ}

variable (G) in
/-- The bound for sets of `m` rows, for all `m`. -/
def Bound (w : I → V → ℝ) : Prop := ∀ m : ℕ,
  ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean w fun x ↦ ((clearRows G x).choose m : ℝ)

lemma mean_choose_nonneg (w0 : ∀ i u, 0 ≤ w i u) (m : ℕ) :
    0 ≤ mean w fun x ↦ ((clearRows G x).choose m : ℝ) :=
  sum_nonneg fun x _ ↦ mul_nonneg (prob_nonneg w0 x) (Nat.cast_nonneg _)

/-- The cases `m = 0` and `m ≥ n` follow from the others. -/
lemma Bound.of_lt (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1)
    (h : ∀ m, 0 < m → m < Fintype.card I →
      ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean w fun x ↦ ((clearRows G x).choose m : ℝ)) :
    Bound G w := by
  have zero : ((Fintype.card I).choose 0 : ℝ) / 2 ^ 0 ≤
      mean w fun x ↦ ((clearRows G x).choose 0 : ℝ) := by
    simp [mean_const w1]
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact zero
  rcases lt_trichotomy m (Fintype.card I) with hn | hn | hn
  · exact h m hm hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [zero_add] at hn ⊢
    have h1 : ((Fintype.card I).choose k : ℝ) / 2 ^ k ≤
        mean w fun x ↦ ((clearRows G x).choose k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      exacts [zero, h k hk (by omega)]
    have h2 : (mean w fun x ↦ ((clearRows G x).choose k : ℝ)) ≤
        mean w fun x ↦ (k + 1 : ℝ) * ((clearRows G x).choose (k + 1) : ℝ) := by
      refine mean_mono w0 fun x _ ↦ ?_
      have h3 : clearRows G x ≤ k + 1 := hn ▸ card_le_univ _
      have h4 : clearRows G x + 1 ≠ k + 1 := hn ▸ clear_add_one_ne x
      rcases h3.eq_or_lt with h5 | h5
      · simp [h5]
      · rw [Nat.choose_eq_zero_of_lt (by omega : clearRows G x < k), Nat.cast_zero]
        positivity
    rw [mean_mul_left] at h2
    have h3 := h1.trans h2
    rw [← hn, Nat.choose_succ_self_right, Nat.cast_add_one, ← mul_one_div] at h3
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    rw [← hn, Nat.choose_self, Nat.cast_one]
    refine le_trans ?_ h4
    gcongr
    exacts [one_le_two, Nat.le_succ k]
  · rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_div]
    exact mean_choose_nonneg w0 m

end ClearRows.Sets
