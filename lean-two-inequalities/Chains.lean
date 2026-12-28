module

public import Definitions
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Long subdivisions: the final summation

`paper/cacti-and-subdivisions.pdf`, Section 6. Deleting a row inside a subdivided edge leaves
tails with `i` and `j` rows. `convolution` is the bound (6.2), and `of_chain_bounds` derives
the second inequality from the bounds on the deletion counts, which are hypotheses here. They
are proved in the paper, not in Lean. `restricted_path` is the arithmetic of Lemma 3.1.
-/

namespace BranchDeletion
open Finset Finset.HasAntidiagonal
open scoped Classical
noncomputable section

/-- The arithmetic for a finite path restricted at its first row. Link i
joins i to i+1. The hypotheses give the elementary two-row estimates and
the increment at each successive leaf. Pairs are taken from the far end. -/
theorem restricted_path {N : ℕ} (g e : ℕ → ℝ) (s : ℝ) (hs : s ≤ 1)
    (nonneg : ∀ i, 0 ≤ e i)
    (pair : ∀ i, 1 ≤ i → i + 2 ≤ N → e i + e (i+1) ≤ 2)
    (first : 2 - s ≤ g 2) (second : 4 - 2*s - e 1 ≤ g 2)
    (extra : ∀ i, 2 ≤ i → i + 1 ≤ N → g i + (1-s) * (2-e i) ≤ g (i+1))
    (n : ℕ) (hn : n + 2 ≤ N) :
    1 + ((n : ℝ) + 1) * (1-s) ≤ g (n+2) := by
  have pos : 0 ≤ 1-s := sub_nonneg.mpr hs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num; linarith
    | 1 =>
      have h := extra 2 (by decide) hn
      have p := pair 1 (by decide) hn
      norm_num at h p ⊢
      by_cases small : e 1 ≤ 1
      · nlinarith [mul_nonneg pos (show 0 ≤ 2-e 2 by
          linarith [nonneg 1])]
      · nlinarith [mul_nonneg pos (show 0 ≤ 1-e 2 by linarith)]
    | n+2 =>
      have prev := ih n (by omega) (by omega)
      have p := pair (n+2) (by omega) hn
      have f := extra (n+2) (by omega) (by omega)
      have g' := extra (n+2+1) (by omega) hn
      push_cast
      nlinarith only [prev, f, g', mul_nonneg pos (sub_nonneg.mpr p)]

def a : ℕ → ℝ
  | 0 => 1
  | n+1 => a n * (2 * n + 1) / (2 * (n + 1 : ℝ))

theorem a_zero : a 0 = 1 := rfl
theorem a_succ (n : ℕ) : a (n+1) = a n * (2 * n + 1) / (2 * (n + 1 : ℝ)) := rfl

theorem a_pos (n : ℕ) : 0 < a n := by
  induction n with
  | zero => norm_num [a]
  | succ n ih => rw [a]; positivity

theorem step (n : ℕ) : ((n : ℝ) + 1) * a (n+1) = ((n : ℝ) + 1/2) * a n := by
  rw [a]; field_simp

theorem lower_sq (n : ℕ) : 1 ≤ 4 * (n + 1 : ℝ) * a (n+1)^2 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    push_cast
    apply le_trans ih
    rw [a_succ (n+1)]
    push_cast
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    field_simp
    nlinarith [sq_nonneg (a (n+1))]

def w : ℕ → ℝ
  | 0 => 1
  | 1 => 1/2
  | n+2 => a (n+1)

theorem tail (n : ℕ) : 1 / (2 * Real.sqrt (n + 1 : ℝ)) ≤ w (n+2) := by
  rw [w, div_le_iff₀ (by positivity)]
  have hp := a_pos (n+1)
  have he : (a (n+1) * (2 * Real.sqrt (n + 1 : ℝ)))^2 =
      4 * (n + 1 : ℝ) * a (n+1)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hn : 0 ≤ a (n+1) * (2 * Real.sqrt (n + 1 : ℝ)) := by positivity
  nlinarith [lower_sq n]

theorem square (n : ℕ) : ∑ p ∈ antidiagonal n, a p.1 * a p.2 = 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    calc
      _ = (∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) * a p.1 * a p.2) +
          ∑ p ∈ antidiagonal (n+1), (p.2 : ℝ) * a p.2 * a p.1 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p hp ↦ ?_
        have h : (p.1 : ℝ) + p.2 = n + 1 := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← h]
        ring
      _ = ((n : ℝ) + 1) * (∑ p ∈ antidiagonal n, a p.1 * a p.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, step]
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h : (p.1 : ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← h]
        ring
      _ = _ := by rw [ih]

theorem mixed (n : ℕ) :
    ∑ p ∈ antidiagonal n, a p.1 * w (p.2+1) = 1 - a n / 2 := by
  cases n with
  | zero => norm_num [a, w]
  | succ n =>
    have h := square (n+1)
    rw [Finset.Nat.sum_antidiagonal_succ'] at h ⊢
    simp only [w, a_zero, mul_one] at h ⊢
    linarith

theorem bonus (n : ℕ) : 2 * a (n+1) - a n ≤ 1/4 := by
  cases n with
  | zero => norm_num [a]
  | succ n =>
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      apply le_trans _ ih
      rw [a_succ (n+1+1), a_succ (n+1)]
      push_cast
      have hp := a_pos (n+1)
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]

theorem convolution (n : ℕ) : ∑ p ∈ antidiagonal n, w p.1 * w p.2 ≤ 5/4 := by
  match n with
  | 0 => norm_num [w]
  | 1 => norm_num [Finset.Nat.sum_antidiagonal_succ, w]
  | 2 => norm_num [Finset.Nat.sum_antidiagonal_succ, w, a]
  | n+3 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.sum_antidiagonal_succ]
    have h := mixed (n+1)
    rw [Finset.Nat.sum_antidiagonal_succ] at h
    simp only [w, a_zero, one_mul] at h ⊢
    linarith [bonus (n+1)]

/-- The outer rows and the indexed interiors form a partition. The two
bounds on their deletion counts are inputs from the capacity argument. -/
theorem of_chain_bounds {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    {E : Type*} [Fintype E] (outer : Finset R) (n : E → ℕ)
    (inner : E → ℕ × ℕ → R) (D : ℝ) (hd : 0 < D)
    (partition : ∀ f : R → ℝ, (∑ r, f r) = (∑ r ∈ outer, f r) +
      ∑ e, ∑ p ∈ antidiagonal (n e), f (inner e p))
    (ho : ∀ r ∈ outer, 2 * D ≤ count G m 0 (univ.erase r))
    (hi : ∀ e, ∀ p ∈ antidiagonal (n e), D ≤
      2 * (w p.1 * w p.2) * count G m 0 (univ.erase (inner e p)))
    (budget : (outer.card : ℝ) / 2 + 5 / 2 * Fintype.card E ≤ D)
    : SecondInequality G m := by
  let Z (r : R) := count G m 0 (univ.erase r)
  have hz : ∀ r, 0 < Z r := by
    intro r
    by_contra! h
    have no : r ∉ outer := fun hr ↦ by linarith [show 2 * D ≤ Z r from ho r hr]
    have ni : ∀ e, ∀ p ∈ antidiagonal (n e), inner e p ≠ r := by
      intro e p hp heq
      have hw : ∀ i, 0 ≤ w i := by
        intro i
        match i with
        | 0 | 1 => norm_num [w]
        | i+2 => exact (a_pos (i+1)).le
      have bound := hi e p hp
      rw [heq] at bound
      exact (not_le_of_gt hd) (bound.trans
        (mul_nonpos_of_nonneg_of_nonpos (by have := hw p.1; have := hw p.2; positivity) h))
    have gone := partition (fun j ↦ if j = r then (1:ℝ) else 0)
    rw [sum_eq_zero (s := outer) (fun j hj ↦ ite_eq_right (show j ≠ r from
      fun h ↦ no (h ▸ hj))), sum_eq_zero (s := univ) (fun e _ ↦ sum_eq_zero
        (fun p hp ↦ ite_eq_right (ni e p hp)))] at gone
    simp at gone
  refine ⟨hz, ?_⟩
  apply le_of_mul_le_mul_left _ hd
  rw [mul_one, mul_sum, partition]
  apply le_trans _ budget
  apply add_le_add
  · have key : ∀ r ∈ outer, D * (1 / Z r) ≤ 1 / 2 := by
      intro r hr
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (hz r)]
      linarith [show 2 * D ≤ Z r from ho r hr]
    exact (sum_le_sum key).trans (by simp [div_eq_mul_inv])
  · have key (e : E) : ∑ p ∈ antidiagonal (n e), D * (1 / Z (inner e p)) ≤ 5 / 2 := by
      calc
        _ ≤ ∑ p ∈ antidiagonal (n e), 2 * (w p.1 * w p.2) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [← mul_div_assoc, mul_one, div_le_iff₀ (hz _)]
          exact hi e p hp
        _ ≤ 5 / 2 := by rw [← mul_sum]; linarith [convolution (n e)]
    exact (sum_le_sum (fun e (_ : e ∈ univ) ↦ key e)).trans (by simp [mul_comm])

/-- Equality in the numerical envelope already occurs for three interior rows. -/
theorem sharp : ∑ p ∈ antidiagonal (2 : ℕ), w p.1 * w p.2 = 5/4 := by
  norm_num [Finset.Nat.sum_antidiagonal_succ, w, a]

theorem cubic_budget (q : ℕ) (hq : 6 ≤ q) :
    17 * (q : ℝ) / 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (6 : ℝ) ≤ q := by exact_mod_cast hq
    linarith

end
end BranchDeletion

#print axioms BranchDeletion.restricted_path
#print axioms BranchDeletion.tail
#print axioms BranchDeletion.convolution
#print axioms BranchDeletion.of_chain_bounds
#print axioms BranchDeletion.cubic_budget
