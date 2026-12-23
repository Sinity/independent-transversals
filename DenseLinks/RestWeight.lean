module

public import DenseLinks.Measured
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The weighted count, sorted by the label of one row
-/

@[expose] public section

namespace DenseLinks.MeasuredGraph

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R] {G : MeasuredGraph R V} {M : R}

/-- Averaging over transversals may be done by first choosing the label of row `M`. -/
theorem sum_massProd_mul (G : MeasuredGraph R V) (M : R) (F : (R → V) → ℝ) :
    ∑ x, G.massProd x * F x
      = ∑ m, G.mass M m * ∑ x, G.massProd x * F (Function.update x M m) := by
  have hswap : ∀ (m : V) (x : R → V),
      G.mass M (x M) * G.massProd (Function.update x M m) = G.mass M m * G.massProd x := by
    intro m x
    have h : ∀ y : R → V, G.massProd y = G.mass M (y M) * ∏ r ∈ univ.erase M, G.mass r (y r) :=
      fun y ↦ (mul_prod_erase univ (fun r ↦ G.mass r (y r)) (mem_univ M)).symm
    rw [h, h x, Function.update_self]
    have : ∏ r ∈ univ.erase M, G.mass r (Function.update x M m r)
        = ∏ r ∈ univ.erase M, G.mass r (x r) :=
      prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (ne_of_mem_erase hr)]
    rw [this]
    ring
  calc ∑ x, G.massProd x * F x
      = ∑ q : V × (R → V), G.mass M q.1 * (G.massProd q.2 * F q.2) := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul, G.sum_mass, one_mul]
    _ = ∑ q : V × (R → V),
          G.mass M q.1 * (G.massProd q.2 * F (Function.update q.2 M q.1)) := by
        refine sum_nbij' (fun q ↦ (q.2 M, Function.update q.2 M q.1))
          (fun q ↦ (q.2 M, Function.update q.2 M q.1)) (fun _ _ ↦ mem_univ _)
          (fun _ _ ↦ mem_univ _) (fun q _ ↦ by simp) (fun q _ ↦ by simp) fun q _ ↦ ?_
        simp only [Function.update_idem, Function.update_eq_self]
        rw [← mul_assoc, ← mul_assoc, hswap]
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]

open scoped Classical in
/-- The weighted count of the independent choices in the rows other than `M` that contain no
neighbour of the label `m` of `M`. -/
noncomputable def restWeight (G : MeasuredGraph R V) (M : R) (u : R → V → ℝ) (m : V) : ℝ :=
  ∑ x : R → V, G.massProd x * (if (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧
    ∀ s, ¬ G.adj M m s (x s) then Real.exp (∑ r, if r = M then 0 else u r (x r)) else 0)

theorem restWeight_nonneg (u : R → V → ℝ) (m : V) : 0 ≤ G.restWeight M u m :=
  sum_nonneg fun x _ ↦ mul_nonneg (G.massProd_nonneg x) (by split_ifs <;> positivity)

/-- The weighted count, sorted by the label of row `M`. -/
theorem weight_eq_sum_restWeight (u : R → V → ℝ) :
    G.weight u = ∑ m, G.mass M m * (Real.exp (u M m) * G.restWeight M u m) := by
  rw [weight, sum_massProd_mul G M]
  refine sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [restWeight, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hiff : G.Indep (Function.update x M m) ↔
      (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧ ∀ s, ¬ G.adj M m s (x s) := by
    constructor
    · refine fun h ↦ ⟨fun r s hr hs ↦ ?_, fun s hs ↦ ?_⟩
      · simpa [hr, hs] using h r s
      · have := h M s
        rw [Function.update_self, Function.update_of_ne (G.ne hs).symm] at this
        exact this hs
    · intro h r s hrs
      by_cases hr : r = M
      · subst hr
        rw [Function.update_self, Function.update_of_ne (G.ne hrs).symm] at hrs
        exact h.2 s hrs
      by_cases hs : s = M
      · subst hs
        rw [Function.update_self, Function.update_of_ne hr] at hrs
        exact h.2 r (G.symm hrs)
      · rw [Function.update_of_ne hr, Function.update_of_ne hs] at hrs
        exact h.1 r s hr hs hrs
  have hsum : ∑ r, u r (Function.update x M m r)
      = u M m + ∑ r, if r = M then 0 else u r (x r) := by
    have h : ∀ r, u r (Function.update x M m r)
        = (if r = M then u M m else 0) + if r = M then 0 else u r (x r) := by
      intro r
      split_ifs with hr
      · subst hr; simp
      · simp [hr]
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  by_cases h : G.Indep (Function.update x M m)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hsum, Real.exp_add]
    ring
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    ring

end DenseLinks.MeasuredGraph
