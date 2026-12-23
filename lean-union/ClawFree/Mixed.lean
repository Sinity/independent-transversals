module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import ClawFree.Eigen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inequality of Alexandrov-Fenchel type

Let `b j` be a sequence of numbers for every `j : ι`. For vectors `u₁, ..., uₙ` on `ι` let
`mixed b [u₁, ..., uₙ]` be the sum over all `f : {1, ..., n} → ι` of `∏ i, uᵢ (f i)` times
`∏ j, b j (number of i with f i = j)`. If the sequences are positive and log-concave and the vectors
`v` and `R` are positive, then

`mixed b (u :: u :: R) * mixed b (v :: v :: R) ≤ mixed b (u :: v :: R) ^ 2`.

This is proved by induction on the length of `R`. For `R = []` the form is a square of a linear form
minus a sum of squares. For `R = w :: R'` the inequality for `R'`, with one more element of `ι`
fixed, is the assumption of `sum_mul_sum_nonpos`, so the form is not positive on a hyperplane.
-/

public section

namespace ClawFree

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The sequences after one element of `ι` is used. -/
@[expose] def shift (b : ι → ℕ → ℝ) (r : ι) : ι → ℕ → ℝ :=
  fun j k ↦ b j (if j = r then k + 1 else k)

theorem shift_comm (b : ι → ℕ → ℝ) (r q : ι) : shift (shift b r) q = shift (shift b q) r := by
  ext j k
  simp only [shift]
  split_ifs <;> rfl

/-- Positive log-concave sequences. -/
@[expose] def Good (b : ι → ℕ → ℝ) : Prop :=
  ∀ j k, 0 < b j k ∧ b j k * b j (k + 2) ≤ b j (k + 1) ^ 2

theorem Good.shift {b : ι → ℕ → ℝ} (hb : Good b) (r : ι) : Good (shift b r) := by
  intro j k
  simp only [ClawFree.shift]
  split_ifs
  exacts [hb j (k + 1), hb j k]

variable [Fintype ι]

/-- The sum over all ways to choose an element of `ι` for every vector. -/
@[expose] noncomputable def mixed : (ι → ℕ → ℝ) → List (ι → ℝ) → ℝ
  | b, [] => ∏ j, b j 0
  | b, u :: R => ∑ r, u r * mixed (shift b r) R

variable {b : ι → ℕ → ℝ} {u v : ι → ℝ} {L R : List (ι → ℝ)}

theorem mixed_cons (b : ι → ℕ → ℝ) (u : ι → ℝ) (R : List (ι → ℝ)) :
    mixed b (u :: R) = ∑ r, u r * mixed (shift b r) R := by
  rw [mixed]

theorem mixed_perm (h : L.Perm R) : ∀ b, mixed b L = mixed b R := by
  induction h with
  | nil => exact fun _ ↦ rfl
  | cons u _ ih => exact fun b ↦ by simp only [mixed_cons, ih]
  | swap u v R =>
    intro b
    simp only [mixed_cons, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ by rw [shift_comm]; ring
  | trans _ _ h1 h2 => exact fun b ↦ (h1 b).trans (h2 b)

theorem mixed_add_smul (b : ι → ℕ → ℝ) (u v : ι → ℝ) (t : ℝ) (R : List (ι → ℝ)) :
    mixed b ((u + t • v) :: R) = mixed b (u :: R) + t * mixed b (v :: R) := by
  simp only [mixed_cons, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ ↦ by ring

theorem mixed_pos [Nonempty ι] (hR : ∀ u ∈ R, ∀ r, 0 < u r) :
    ∀ {b : ι → ℕ → ℝ}, Good b → 0 < mixed b R := by
  induction R with
  | nil => exact fun hb ↦ prod_pos fun j _ ↦ (hb j 0).1
  | cons u R ih =>
    intro b hb
    rw [mixed_cons]
    exact sum_pos (fun r _ ↦ mul_pos (hR u List.mem_cons_self r)
      (ih (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv)) (hb.shift r))) univ_nonempty

/-- It is enough that the form is not positive for one vector `u + t • v`. -/
private theorem mul_le_sq_of_nonpos {t : ℝ} (hv : 0 ≤ mixed b (v :: v :: R))
    (h : mixed b ((u + t • v) :: (u + t • v) :: R) ≤ 0) :
    mixed b (u :: u :: R) * mixed b (v :: v :: R) ≤ mixed b (u :: v :: R) ^ 2 := by
  have h1 : mixed b (u :: (u + t • v) :: R) =
      mixed b (u :: u :: R) + t * mixed b (u :: v :: R) := by
    rw [mixed_perm (.swap _ _ _), mixed_add_smul, mixed_perm (.swap v u R)]
  have h2 : mixed b (v :: (u + t • v) :: R) =
      mixed b (u :: v :: R) + t * mixed b (v :: v :: R) := by
    rw [mixed_perm (.swap _ _ _), mixed_add_smul]
  rw [mixed_add_smul, h1, h2] at h
  nlinarith [sq_nonneg (mixed b (u :: v :: R) + t * mixed b (v :: v :: R)),
    mul_nonneg hv (neg_nonneg.mpr h)]

private theorem prod_shift_shift (hb : Good b) (r q : ι) :
    ∏ j, shift (shift b r) q j 0 = (∏ j, b j 0) *
      ((if q = r then b q 2 / b q 1 else b q 1 / b q 0) * (b r 1 / b r 0)) := by
  have h : ∀ j, shift (shift b r) q j 0 = b j 0 *
      ((if j = q then (if j = r then b j 2 / b j 1 else b j 1 / b j 0) else 1) *
        if j = r then b j 1 / b j 0 else 1) := by
    intro j
    have h0 := (hb j 0).1.ne'
    have h1 := (hb j 1).1.ne'
    simp only [shift]
    split_ifs <;> field_simp
  simp only [h, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- The form for `R = []`. -/
private theorem mixed_pair_nonpos (hb : Good b) (hu : ∑ r, u r * (b r 1 / b r 0) = 0) :
    mixed b [u, u] ≤ 0 := by
  have h : ∀ r, ∑ q, u q * ∏ j, shift (shift b r) q j 0 =
      (∏ j, b j 0) * (b r 1 / b r 0) * (u r * (b r 2 / b r 1 - b r 1 / b r 0)) := by
    intro r
    have h1 : ∀ q, u q * ∏ j, shift (shift b r) q j 0 = (∏ j, b j 0) * (b r 1 / b r 0) *
        (u q * (b q 1 / b q 0) + if q = r then u q * (b q 2 / b q 1 - b q 1 / b q 0) else 0) := by
      intro q
      rw [prod_shift_shift hb]
      split_ifs <;> ring
    simp only [h1, ← mul_sum, sum_add_distrib, hu, zero_add, sum_ite_eq', mem_univ, ite_true]
  simp only [mixed, h]
  refine sum_nonpos fun r _ ↦ ?_
  have h0 := (hb r 0).1
  have h1 := (hb r 1).1
  have h2 : b r 2 / b r 1 - b r 1 / b r 0 ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ h1 h0]
    linarith [(hb r 0).2]
  have h3 : 0 ≤ (∏ j, b j 0) * (b r 1 / b r 0) :=
    mul_nonneg (prod_nonneg fun j _ ↦ (hb j 0).1.le) (div_pos h1 h0).le
  nlinarith [mul_nonneg (mul_nonneg h3 (sq_nonneg (u r))) (neg_nonneg.mpr h2)]

/-- **Inequality of Alexandrov-Fenchel type.** -/
theorem mixed_mul_le_sq [Nonempty ι] (hR : ∀ w ∈ R, ∀ r, 0 < w r) :
    ∀ {b : ι → ℕ → ℝ}, Good b → ∀ u {v : ι → ℝ}, (∀ r, 0 < v r) →
      mixed b (u :: u :: R) * mixed b (v :: v :: R) ≤ mixed b (u :: v :: R) ^ 2 := by
  induction R with
  | nil =>
    intro b hb u v hv
    have hv' : 0 < ∑ r, v r * (b r 1 / b r 0) :=
      sum_pos (fun r _ ↦ mul_pos (hv r) (div_pos (hb r 1).1 (hb r 0).1)) univ_nonempty
    refine mul_le_sq_of_nonpos
      (t := -(∑ r, u r * (b r 1 / b r 0)) / ∑ r, v r * (b r 1 / b r 0))
      (mixed_pos (by simp [hv]) hb).le (mixed_pair_nonpos hb ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum]
    rw [div_mul_cancel₀ _ hv'.ne', add_neg_cancel]
  | cons w R ih =>
    intro b hb u v hv
    have hw := hR w List.mem_cons_self
    have hR' : ∀ u ∈ R, ∀ r, 0 < u r := fun u hu ↦ hR u (List.mem_cons_of_mem _ hu)
    have hpos : ∀ {b : ι → ℕ → ℝ} {x : ι → ℝ}, Good b → (∀ r, 0 < x r) →
        0 < mixed b (x :: w :: R) := fun hb hx ↦
      mixed_pos (List.forall_mem_cons.mpr ⟨hx, hR⟩) hb
    have hform : ∀ {x : ι → ℝ}, mixed b (x :: w :: w :: R) = 0 →
        mixed b (x :: x :: w :: R) ≤ 0 := by
      intro x hx
      have hA : ∀ (x : ι → ℝ) (r : ι), ∑ q, mixed (shift (shift b r) q) (w :: R) * x q =
          mixed (shift b r) (x :: w :: R) := fun x r ↦ by
        rw [mixed_cons (shift b r)]
        exact sum_congr rfl fun q _ ↦ mul_comm _ _
      have h := sum_mul_sum_nonpos (A := fun r q ↦ mixed (shift (shift b r) q) (w :: R)) (w := w)
        (P := fun r ↦ mixed (shift b r) (w :: w :: R)) (fun r q ↦ by rw [shift_comm])
        (fun r q ↦ mixed_pos hR ((hb.shift r).shift q)) hw (hA w) (fun y ↦ ?_)
        (by rwa [← mixed_cons]) (x := x)
      · simp only [hA] at h
        rwa [← mixed_cons] at h
      · simp only [hA]
        rw [← mixed_cons, mixed_perm (L := y :: y :: w :: R) (R := w :: y :: y :: R)
          (List.perm_middle (l₁ := [y, y])), mixed_cons]
        refine sum_le_sum fun r _ ↦ ?_
        have h1 := hpos (hb.shift r) hw
        have h2 := ih hR' (hb.shift r) y hw
        rw [div_mul_eq_mul_div, le_div_iff₀ h1, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (hw r).le
    have hv' : 0 < mixed b (v :: w :: w :: R) :=
      mixed_pos (List.forall_mem_cons.mpr ⟨hv, List.forall_mem_cons.mpr ⟨hw, hR⟩⟩) hb
    refine mul_le_sq_of_nonpos (t := -mixed b (u :: w :: w :: R) / mixed b (v :: w :: w :: R))
      (mixed_pos (List.forall_mem_cons.mpr ⟨hv, List.forall_mem_cons.mpr ⟨hv, hR⟩⟩) hb).le
      (hform ?_)
    rw [mixed_add_smul, div_mul_cancel₀ _ hv'.ne', add_neg_cancel]

end ClawFree
