module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials with nonnegative coefficients

All polynomials are in the variable `z`. With `b = z / 2` and `a = 1 + z / 2` the polynomial for a
ring of `n` rows is `ring n = a ^ n + b ^ n`, and for a path of `n` rows it is
`path (n + 1) = a ^ (n + 1) - b ^ (n + 1)`.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

/-- All coefficients are nonnegative. -/
def Nonneg (p : ℝ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

lemma Nonneg.zero : Nonneg 0 := fun k ↦ by simp

lemma Nonneg.add {p q : ℝ[X]} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p + q) := fun k ↦ by
  rw [coeff_add]
  exact add_nonneg (hp k) (hq k)

lemma Nonneg.mul {p q : ℝ[X]} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p * q) := fun k ↦ by
  rw [coeff_mul]
  exact sum_nonneg fun x _ ↦ mul_nonneg (hp _) (hq _)

lemma Nonneg.C {r : ℝ} (hr : 0 ≤ r) : Nonneg (C r) := fun k ↦ by
  rw [coeff_C]
  split_ifs <;> simp [hr]

lemma Nonneg.one : Nonneg 1 := Nonneg.C (r := 1) zero_le_one

lemma Nonneg.pow {p : ℝ[X]} (hp : Nonneg p) (n : ℕ) : Nonneg (p ^ n) := by
  induction n with
  | zero => simpa using Nonneg.one
  | succ n ih => simpa [pow_succ] using ih.mul hp

lemma Nonneg.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) := fun k ↦ by
  rw [finsetSum_coeff]
  exact sum_nonneg fun i hi ↦ h i hi k

/-- The polynomial `z / 2`. -/
noncomputable def b : ℝ[X] := C (1 / 2) * X

/-- The polynomial `1 + z / 2`. -/
noncomputable def a : ℝ[X] := 1 + b

/-- The polynomial `1 + z`. -/
noncomputable def w : ℝ[X] := a + b

/-- Half of `w ^ 2 - 1`. -/
noncomputable def u : ℝ[X] := 2 * (a * b)

lemma w_eq : w = 1 + X := by
  have h : C (1 / 2 : ℝ) * 2 = 1 := by
    rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]
    norm_num
  rw [w, a, b]
  linear_combination X * h

lemma two_mul_u : 2 * u = w ^ 2 - 1 := by
  rw [u, w, a]
  ring

lemma half_mul_u : C (1 / 2) * u = a * b := by
  have h : C (1 / 2 : ℝ) * 2 = 1 := by
    rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]
    norm_num
  rw [u]
  linear_combination a * b * h

lemma nonneg_b : Nonneg b := (Nonneg.C (by norm_num)).mul fun k ↦ by
  rw [coeff_X]
  split_ifs <;> norm_num

lemma nonneg_a : Nonneg a := Nonneg.one.add nonneg_b

lemma nonneg_u : Nonneg u := by
  rw [u, two_mul]
  exact (nonneg_a.mul nonneg_b).add (nonneg_a.mul nonneg_b)

/-- The polynomial for a ring of `n` rows, and `1` without rows. -/
noncomputable def ring (n : ℕ) : ℝ[X] := if n = 0 then 1 else a ^ n + b ^ n

/-- The polynomial for a path of `n - 1` rows. -/
noncomputable def path (n : ℕ) : ℝ[X] := a ^ n - b ^ n

lemma nonneg_ring (n : ℕ) : Nonneg (ring n) := by
  unfold ring
  split_ifs
  exacts [Nonneg.one, (nonneg_a.pow n).add (nonneg_b.pow n)]

lemma ring_succ (n : ℕ) : ring (n + 1) = a ^ (n + 1) + b ^ (n + 1) := ite_eq_right n.succ_ne_zero

lemma ring_mul_ring (m n : ℕ) : Nonneg (ring m * ring n - ring (m + n)) := by
  rcases m with _ | m
  · simpa [ring] using Nonneg.zero
  rcases n with _ | n
  · simpa [ring] using Nonneg.zero
  have h : ring (m + 1) * ring (n + 1) - ring (m + 1 + (n + 1)) =
      a ^ (m + 1) * b ^ (n + 1) + b ^ (m + 1) * a ^ (n + 1) := by
    rw [ring_succ, ring_succ, show m + 1 + (n + 1) = m + n + 1 + 1 by omega, ring_succ]
    ring
  rw [h]
  exact ((nonneg_a.pow _).mul (nonneg_b.pow _)).add ((nonneg_b.pow _).mul (nonneg_a.pow _))

lemma path_add_two (n : ℕ) : path (n + 2) = w * path (n + 1) - a * b * path n := by
  rw [path, path, path, w]
  ring

lemma ring_add_two (n : ℕ) : ring (n + 2) = w * path (n + 2) - 2 * (a * b) * path (n + 1) := by
  rw [ring_succ, path, path, w, a]
  ring

lemma path_sub_ring (n : ℕ) : Nonneg (path (n + 2) - ring (n + 1)) := by
  induction n with
  | zero =>
    have h : path (0 + 2) - ring (0 + 1) = 0 := by
      rw [path, ring_succ, a]
      ring
    rw [h]
    exact Nonneg.zero
  | succ n ih =>
    have h : path (n + 1 + 2) - ring (n + 1 + 1) =
        b * (path (n + 2) - ring (n + 1)) + b * a ^ (n + 1) := by
      rw [path, path, ring_succ, ring_succ, a]
      ring
    rw [h]
    exact (nonneg_b.mul ih).add (nonneg_b.mul (nonneg_a.pow _))

lemma nonneg_path (n : ℕ) : Nonneg (path (n + 1)) := by
  rcases n with _ | n
  · have h : path (0 + 1) = 1 := by
      rw [path, a]
      ring
    rw [h]
    exact Nonneg.one
  · simpa using (path_sub_ring n).add (nonneg_ring (n + 1))

end ClearRows.Links
