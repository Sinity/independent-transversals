module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums over four labels

A pattern of four labels says which of them are in the same row and which are in conflict. For a
function `G` of patterns, `System.sum4 G` is the weighted sum of `G` over all choices of four
labels. It does not depend on the order of the labels. So `sum4 G = 0` if the sum of `G` over all
orders is zero for every possible pattern, and this is a finite check.
-/

@[expose] public section

open Finset

namespace FreeSets

/-- A pattern of four labels: `sab` is `1` if the labels `a` and `b` are in the same row, and `eab`
is `1` if they are in conflict. Otherwise the entries are `0`. -/
structure Pattern where
  (s01 s02 s03 s12 s13 s23 e01 e02 e03 e12 e13 e23 : ℤ)

namespace Pattern

/-- Exchange the labels `0` and `1`. -/
def swap01 (p : Pattern) : Pattern :=
  ⟨p.s01, p.s12, p.s13, p.s02, p.s03, p.s23, p.e01, p.e12, p.e13, p.e02, p.e03, p.e23⟩

/-- Exchange the labels `1` and `2`. -/
def swap12 (p : Pattern) : Pattern :=
  ⟨p.s02, p.s01, p.s03, p.s12, p.s23, p.s13, p.e02, p.e01, p.e03, p.e12, p.e23, p.e13⟩

/-- Exchange the labels `2` and `3`. -/
def swap23 (p : Pattern) : Pattern :=
  ⟨p.s01, p.s03, p.s02, p.s13, p.s12, p.s23, p.e01, p.e03, p.e02, p.e13, p.e12, p.e23⟩

/-- The sum over the orders of the last two labels. -/
def sym2 (G : Pattern → ℤ) (p : Pattern) : ℤ := G p + G p.swap23

/-- The sum over the orders of the last three labels. -/
def sym3 (G : Pattern → ℤ) (p : Pattern) : ℤ :=
  sym2 G p + (sym2 G p.swap12 + sym2 G p.swap23.swap12)

/-- The sum over all orders. -/
def sym4 (G : Pattern → ℤ) (p : Pattern) : ℤ :=
  sym3 G p + (sym3 G p.swap01 + (sym3 G p.swap12.swap01 + sym3 G p.swap23.swap12.swap01))

/-- Test both values. -/
def bits (f : ℤ → Bool) : Bool := f 0 && f 1

/-- Test both values of a conflict; labels in the same row are not in conflict. -/
def edge (s : ℤ) (f : ℤ → Bool) : Bool := bif s == 1 then f 0 else bits f

/-- To be in the same row is transitive. -/
def triangle (a b c : ℤ) (f : Bool) : Bool := bif a + b + c == 2 then true else f

/-- Test all possible patterns with given `s01` and `s02`. -/
def allWith (f : Pattern → Bool) (s01 s02 : ℤ) : Bool :=
  bits fun s12 ↦ triangle s01 s02 s12 <|
  bits fun s03 ↦ bits fun s13 ↦ triangle s01 s03 s13 <|
  bits fun s23 ↦ triangle s02 s03 s23 <| triangle s12 s13 s23 <|
  edge s01 fun e01 ↦ edge s02 fun e02 ↦ edge s03 fun e03 ↦
  edge s12 fun e12 ↦ edge s13 fun e13 ↦ edge s23 fun e23 ↦
    f ⟨s01, s02, s03, s12, s13, s23, e01, e02, e03, e12, e13, e23⟩

/-- Test all possible patterns. -/
def all (f : Pattern → Bool) : Bool := bits fun s01 ↦ bits fun s02 ↦ allWith f s01 s02

lemma of_bits {f : ℤ → Bool} (h : bits f = true) {v : ℤ} (hv : v = 0 ∨ v = 1) : f v = true := by
  rw [bits, Bool.and_eq_true] at h
  rcases hv with rfl | rfl
  exacts [h.1, h.2]

lemma of_edge {s : ℤ} {f : ℤ → Bool} (h : edge s f = true) {v : ℤ} (hv : v = 0 ∨ v = 1)
    (hs : s = 1 → v = 0) : f v = true := by
  by_cases h1 : s = 1
  · rw [hs h1]
    simpa [edge, h1] using h
  · exact of_bits (by simpa [edge, h1] using h) hv

lemma of_triangle {a b c : ℤ} {f : Bool} (h : triangle a b c f = true) (hs : a + b + c ≠ 2) :
    f = true := by
  simpa [triangle, hs] using h

end Pattern

/-- Rows of weighted labels, each row with total weight `1`, and conflicts between labels of
different rows. -/
structure System (I L : Type*) [Fintype L] [DecidableEq I] where
  row : L → I
  w : L → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∀ i, ∑ x, (if row x = i then w x else 0) = 1
  Adj : L → L → Prop
  symm : ∀ x y, Adj x y → Adj y x
  row_ne : ∀ x y, Adj x y → row x ≠ row y

namespace System

variable {I L : Type*} [Fintype L] [DecidableEq I] (S : System I L)

/-- `1` for two labels in the same row, otherwise `0`. -/
def s (x y : L) : ℤ := if S.row x = S.row y then 1 else 0

open scoped Classical in
/-- `1` for two labels in conflict, otherwise `0`. -/
noncomputable def e (x y : L) : ℤ := if S.Adj x y then 1 else 0

lemma s_eq (x y : L) : S.s x y = 0 ∨ S.s x y = 1 := by unfold s; split_ifs <;> simp

lemma e_eq (x y : L) : S.e x y = 0 ∨ S.e x y = 1 := by unfold e; split_ifs <;> simp

lemma s_comm (x y : L) : S.s x y = S.s y x := by simp only [s, eq_comm]

lemma e_comm (x y : L) : S.e x y = S.e y x := by
  by_cases h : S.Adj x y
  · simp [e, h, S.symm x y h]
  · simpa [e, h] using fun h1 ↦ h (S.symm y x h1)

lemma e_eq_zero {x y : L} (h : S.s x y = 1) : S.e x y = 0 := by
  have h1 : S.row x = S.row y := by simpa [s] using h
  simp [e, show ¬ S.Adj x y from fun h2 ↦ S.row_ne x y h2 h1]

lemma s_triangle (x y z : L) : S.s x y + S.s x z + S.s y z ≠ 2 := by
  unfold s
  split_ifs <;> simp_all

/-- The pattern of four labels. -/
noncomputable def pattern (a b c d : L) : Pattern :=
  ⟨S.s a b, S.s a c, S.s a d, S.s b c, S.s b d, S.s c d,
    S.e a b, S.e a c, S.e a d, S.e b c, S.e b d, S.e c d⟩

lemma of_all {f : Pattern → Bool} (h : Pattern.all f = true) (a b c d : L) :
    f (S.pattern a b c d) = true := by
  have h := Pattern.of_bits h (S.s_eq a b)
  have h := Pattern.of_bits h (S.s_eq a c)
  have h := Pattern.of_triangle (Pattern.of_bits h (S.s_eq b c)) (S.s_triangle a b c)
  have h := Pattern.of_bits h (S.s_eq a d)
  have h := Pattern.of_triangle (Pattern.of_bits h (S.s_eq b d)) (S.s_triangle a b d)
  have h := Pattern.of_triangle (Pattern.of_bits h (S.s_eq c d)) (S.s_triangle a c d)
  have h := Pattern.of_triangle h (S.s_triangle b c d)
  have h := Pattern.of_edge h (S.e_eq a b) S.e_eq_zero
  have h := Pattern.of_edge h (S.e_eq a c) S.e_eq_zero
  have h := Pattern.of_edge h (S.e_eq a d) S.e_eq_zero
  have h := Pattern.of_edge h (S.e_eq b c) S.e_eq_zero
  have h := Pattern.of_edge h (S.e_eq b d) S.e_eq_zero
  exact Pattern.of_edge h (S.e_eq c d) S.e_eq_zero

/-- The weighted sum over all choices of four labels. -/
noncomputable def sum4 (G : Pattern → ℤ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, S.w a * S.w b * S.w c * S.w d * (G (S.pattern a b c d) : ℝ)

lemma sum4_add (G H : Pattern → ℤ) : S.sum4 (fun p ↦ G p + H p) = S.sum4 G + S.sum4 H := by
  simp only [sum4, Int.cast_add, mul_add, sum_add_distrib]

lemma sum4_mul (k : ℤ) (G : Pattern → ℤ) : S.sum4 (fun p ↦ k * G p) = k * S.sum4 G := by
  simp only [sum4, Int.cast_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
    sum_congr rfl fun d _ ↦ by ring

lemma sum4_swap01 (G : Pattern → ℤ) : S.sum4 (fun p ↦ G p.swap01) = S.sum4 G := by
  rw [sum4, sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
    sum_congr rfl fun d _ ↦ ?_
  rw [show (S.pattern b a c d).swap01 = S.pattern a b c d by
    simp only [pattern, Pattern.swap01, S.s_comm b a, S.e_comm b a]]
  ring

lemma sum4_swap12 (G : Pattern → ℤ) : S.sum4 (fun p ↦ G p.swap12) = S.sum4 G := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  beta_reduce
  rw [show (S.pattern a c b d).swap12 = S.pattern a b c d by
    simp only [pattern, Pattern.swap12, S.s_comm c b, S.e_comm c b]]
  ring

lemma sum4_swap23 (G : Pattern → ℤ) : S.sum4 (fun p ↦ G p.swap23) = S.sum4 G := by
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  beta_reduce
  rw [show (S.pattern a b d c).swap23 = S.pattern a b c d by
    simp only [pattern, Pattern.swap23, S.s_comm d c, S.e_comm d c]]
  ring

lemma sum4_sym4 (G : Pattern → ℤ) : S.sum4 (Pattern.sym4 G) = 24 * S.sum4 G := by
  have h2 : S.sum4 (Pattern.sym2 G) = 2 * S.sum4 G := by
    unfold Pattern.sym2
    rw [sum4_add, sum4_swap23]
    ring
  have h3 : S.sum4 (Pattern.sym3 G) = 6 * S.sum4 G := by
    unfold Pattern.sym3
    rw [sum4_add, sum4_add, S.sum4_swap23 fun p ↦ Pattern.sym2 G p.swap12, sum4_swap12, h2]
    ring
  unfold Pattern.sym4
  rw [sum4_add, sum4_add, sum4_add, S.sum4_swap23 fun p ↦ Pattern.sym3 G p.swap12.swap01,
    S.sum4_swap12 fun p ↦ Pattern.sym3 G p.swap01, sum4_swap01, h3]
  ring

/-- **The finite check.** -/
theorem sum4_eq_zero {G : Pattern → ℤ}
    (h : (Pattern.all fun p ↦ Pattern.sym4 G p == 0) = true) : S.sum4 G = 0 := by
  have h1 := S.sum4_sym4 G
  rw [sum4, sum_eq_zero] at h1
  · linarith
  · refine fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ ?_
    rw [show Pattern.sym4 G (S.pattern a b c d) = 0 by simpa using S.of_all h a b c d]
    simp

lemma sum4_nonneg {G : Pattern → ℤ} (h : (Pattern.all fun p ↦ decide (0 ≤ G p)) = true) :
    0 ≤ S.sum4 G := by
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ sum_nonneg fun d _ ↦ ?_
  have h1 : 0 ≤ G (S.pattern a b c d) := by simpa using S.of_all h a b c d
  have := S.nonneg a
  have := S.nonneg b
  have := S.nonneg c
  have := S.nonneg d
  have : (0 : ℝ) ≤ G (S.pattern a b c d) := by exact_mod_cast h1
  positivity

end System

end FreeSets
