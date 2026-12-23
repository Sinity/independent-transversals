module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The order of polynomials by their coefficients

`Nonneg p` says that all coefficients of `p` are nonnegative, and `Le p q` that each coefficient of
`p` is at most that of `q`. The tactic `nn` proves `Nonneg` for sums and products, and `mono`
proves `Le` for them.
-/

@[expose] public section

namespace ClearRows.NearRing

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

lemma Nonneg.X : Nonneg X := fun k ↦ by
  rw [coeff_X]
  split_ifs <;> norm_num

lemma Nonneg.pow {p : ℝ[X]} (hp : Nonneg p) (n : ℕ) : Nonneg (p ^ n) := by
  induction n with
  | zero => simpa using Nonneg.one
  | succ n ih => simpa [pow_succ] using ih.mul hp

lemma Nonneg.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) := fun k ↦ by
  rw [finsetSum_coeff]
  exact sum_nonneg fun i hi ↦ h i hi k

lemma Nonneg.prod {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Nonneg.one
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Each coefficient of `p` is at most that of `q`. -/
def Le (p q : ℝ[X]) : Prop := Nonneg (q - p)

variable {p q r s : ℝ[X]}

lemma Le.refl (p : ℝ[X]) : Le p p := by simpa [Le] using Nonneg.zero

lemma Le.trans (h : Le p q) (h' : Le q r) : Le p r := by
  rw [Le, ← sub_add_sub_cancel r q p]
  exact Nonneg.add h' h

lemma Le.sub (h : Le p q) : Nonneg (q - p) := h

lemma Le.nonneg (h : Le p q) (hp : Nonneg p) : Nonneg q := by
  rw [← sub_add_cancel q p]
  exact Nonneg.add h hp

lemma Le.add (h : Le p q) (h' : Le r s) : Le (p + r) (q + s) := by
  rw [Le, add_sub_add_comm]
  exact Nonneg.add h h'

lemma Le.mul (hp : Nonneg p) (hr : Nonneg r) (h : Le p q) (h' : Le r s) :
    Le (p * r) (q * s) := by
  rw [Le, show q * s - p * r = q * (s - r) + (q - p) * r by ring]
  exact ((h.nonneg hp).mul h').add (Nonneg.mul h hr)

lemma Le.mul_left (hr : Nonneg r) (h : Le p q) : Le (p * r) (q * r) := by
  rw [Le, ← sub_mul]
  exact Nonneg.mul h hr

lemma Le.sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ[X]} (h : ∀ i ∈ s, Le (f i) (g i)) :
    Le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Le, ← sum_sub_distrib]
  exact Nonneg.sum h

lemma Le.coeff (h : Le p q) (k : ℕ) : p.coeff k ≤ q.coeff k := by
  have := h k
  rwa [coeff_sub, sub_nonneg] at this

lemma Le.C {a b : ℝ} (h : a ≤ b) : Le (C a) (C b) := by
  rw [Le, ← C_sub]
  exact Nonneg.C (sub_nonneg.mpr h)

/-- The polynomial `1 + z`. -/
noncomputable def w : ℝ[X] := 1 + X

/-- The polynomial `w ^ 2 - 1 = z (z + 2)`. -/
noncomputable def t : ℝ[X] := X * (X + C 2)

lemma w_eq : w = 1 + X := rfl

lemma t_eq : t = w ^ 2 - 1 := by
  rw [t, w, show (C 2 : ℝ[X]) = 2 from rfl]
  ring

lemma Nonneg.w : Nonneg w := Nonneg.one.add Nonneg.X

lemma Nonneg.t : Nonneg t := Nonneg.X.mul (Nonneg.X.add (Nonneg.C two_pos.le))

attribute [irreducible] Nonneg Le w t

/-- Nonnegative coefficients of sums, products and powers. -/
macro "nn" : tactic => `(tactic| repeat' first
  | assumption | exact Nonneg.one | exact Nonneg.X | exact Nonneg.w | exact Nonneg.t
  | exact Nonneg.zero | apply Nonneg.add | apply Nonneg.mul | apply Nonneg.pow
  | (apply Nonneg.C; first | assumption | positivity))

/-- The order of sums and products. -/
macro "mono" : tactic => `(tactic| repeat' first
  | assumption | exact Le.refl _ | apply Le.add | apply Le.mul | (show Nonneg _; nn; done))

end ClearRows.NearRing
