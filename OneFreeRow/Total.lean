module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weighted count of independent choices

All rows use one finite type `V` of labels, and `K r v s w` says that the label `v` of row `r` is
adjacent to the label `w` of row `s`. Only the conflicts between the rows of a set `A` count. Rows
outside `A` have been removed; they keep a probability law, so that they do not change the sum.
-/

@[expose] public section

namespace OneFreeRow

open Finset
open scoped Classical in
/-- The weighted count of the choices without conflicts between rows of `A`. -/
noncomputable def total {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R]
    (K : R → V → R → V → Prop) (A : Finset R) (q : R → V → ℝ) : ℝ :=
  ∑ x : R → V, (∏ r, q r (x r)) *
    if ∀ r ∈ A, ∀ s ∈ A, ¬ K r (x r) s (x s) then 1 else 0

open scoped Classical in
/-- `1` if the labels are not adjacent, and `0` otherwise. -/
noncomputable def free {R V : Type*} (K : R → V → R → V → Prop) (r : R) (v : V) (s : R) (w : V) :
    ℝ := if K r v s w then 0 else 1

variable {R V : Type*} {K : R → V → R → V → Prop}

theorem free_nonneg (r : R) (v : V) (s : R) (w : V) : 0 ≤ free K r v s w := by
  unfold free; split_ifs <;> norm_num

theorem free_le_one (r : R) (v : V) (s : R) (w : V) : free K r v s w ≤ 1 := by
  unfold free; split_ifs <;> norm_num

variable [Fintype R] [Fintype V] [DecidableEq R] {A : Finset R}

theorem total_mono {q q' : R → V → ℝ} (h0 : ∀ r v, 0 ≤ q r v) (h : ∀ r v, q r v ≤ q' r v) :
    total K A q ≤ total K A q' := by
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun r _ ↦ h0 r _) fun r _ ↦ h r _) ?_
  split_ifs <;> norm_num

/-- A sum over all choices, taken first over the label of row `W`. -/
theorem sum_eq_sum_update (W : R) {u : V → ℝ} (hu : ∑ v, u v = 1) (F : (R → V) → ℝ) :
    ∑ x, F x = ∑ x, u (x W) * ∑ w, F (Function.update x W w) := by
  calc ∑ x, F x = ∑ p : (R → V) × V, u p.2 * F p.1 := by
        rw [Fintype.sum_prod_type]
        simp only [← sum_mul, hu, one_mul]
    _ = ∑ p : (R → V) × V, u (p.1 W) * F (Function.update p.1 W p.2) := by
        refine sum_nbij' (fun p ↦ (Function.update p.1 W p.2, p.1 W))
          (fun p ↦ (Function.update p.1 W p.2, p.1 W)) (fun _ _ ↦ mem_univ _)
          (fun _ _ ↦ mem_univ _) (fun p _ ↦ by simp) (fun p _ ↦ by simp) fun p _ ↦ ?_
        simp
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]

/-- **Removing a leaf.** If `W` has conflicts in `A` only with `Y`, then `W` can be removed and each
label of `Y` multiplied by the mass of its completions in `W`. -/
theorem total_eq_total_erase (hK : ∀ {r v s w}, K r v s w → K s w r v)
    {W Y : R} (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y)
    (hleaf : ∀ s ∈ A, ∀ v w, K W v s w → s = Y) {u : V → ℝ} (hu : ∑ v, u v = 1)
    (q : R → V → ℝ) :
    total K A q = total K (A.erase W) (Function.update (Function.update q W u) Y
      fun y ↦ q Y y * ∑ w, q W w * free K W w Y y) := by
  unfold total
  rw [sum_eq_sum_update W hu]
  refine sum_congr rfl fun x _ ↦ ?_
  set q' := Function.update (Function.update q W u) Y
    fun y ↦ q Y y * ∑ w, q W w * free K W w Y y with hq'
  have hYW : Y ∈ univ.erase W := mem_erase.mpr ⟨hWY.symm, mem_univ Y⟩
  set c := ∏ r ∈ (univ.erase W).erase Y, q r (x r) with hc
  have h1 : ∀ w, ∏ r, q r (Function.update x W w r) = q W w * (q Y (x Y) * c) := by
    intro w
    rw [← mul_prod_erase univ _ (mem_univ W), ← mul_prod_erase _ _ hYW, Function.update_self,
      Function.update_of_ne hWY.symm, hc]
    congr 2
    refine prod_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hr))]
  have h2 : ∏ r, q' r (x r)
      = u (x W) * ((q Y (x Y) * ∑ w, q W w * free K W w Y (x Y)) * c) := by
    rw [← mul_prod_erase univ _ (mem_univ W), ← mul_prod_erase _ _ hYW]
    have h3 : q' W = u := by rw [hq', Function.update_of_ne hWY, Function.update_self]
    have h4 : q' Y = fun y ↦ q Y y * ∑ w, q W w * free K W w Y y := by
      rw [hq', Function.update_self]
    rw [h3, h4, hc]
    congr 2
    refine prod_congr rfl fun r hr ↦ ?_
    rw [hq', Function.update_of_ne (ne_of_mem_erase hr),
      Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hr))]
  have h3 : ∀ w, (∀ r ∈ A, ∀ s ∈ A, ¬ K r (Function.update x W w r) s (Function.update x W w s)) ↔
      (∀ r ∈ A.erase W, ∀ s ∈ A.erase W, ¬ K r (x r) s (x s)) ∧ ¬ K W w Y (x Y) := by
    intro w
    constructor
    · refine fun h ↦ ⟨fun r hr s hs ↦ ?_, ?_⟩
      · have := h r (mem_of_mem_erase hr) s (mem_of_mem_erase hs)
        rwa [Function.update_of_ne (ne_of_mem_erase hr),
          Function.update_of_ne (ne_of_mem_erase hs)] at this
      · have := h W hW Y hY
        rwa [Function.update_self, Function.update_of_ne hWY.symm] at this
    · rintro ⟨h, h'⟩ r hr s hs hrs
      by_cases hrW : r = W
      · subst hrW
        have hsY := hleaf s hs _ _ hrs
        subst hsY
        rw [Function.update_self, Function.update_of_ne hWY.symm] at hrs
        exact h' hrs
      by_cases hsW : s = W
      · subst hsW
        have hrY := hleaf r hr _ _ (hK hrs)
        subst hrY
        rw [Function.update_self, Function.update_of_ne hWY.symm] at hrs
        exact h' (hK hrs)
      · rw [Function.update_of_ne hrW, Function.update_of_ne hsW] at hrs
        exact h r (mem_erase.mpr ⟨hrW, hr⟩) s (mem_erase.mpr ⟨hsW, hs⟩) hrs
  rw [h2]
  by_cases hx : ∀ r ∈ A.erase W, ∀ s ∈ A.erase W, ¬ K r (x r) s (x s)
  · rw [ite_eq_left hx, mul_one, mul_assoc, mul_sum, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [h1, free]
    by_cases hw : K W w Y (x Y)
    · rw [ite_eq_right fun h ↦ ((h3 w).mp h).2 hw, ite_eq_left hw]; ring
    · rw [ite_eq_left ((h3 w).mpr ⟨hx, hw⟩), ite_eq_right hw]; ring
  · rw [ite_eq_right hx, mul_zero]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun w _ ↦ ?_)
    rw [ite_eq_right fun h ↦ hx ((h3 w).mp h).1, mul_zero]

/-- The count for one row, if all other rows have probability laws. -/
theorem total_singleton (hne : ∀ {r v s w}, K r v s w → r ≠ s) {W : R} {q : R → V → ℝ}
    (hq : ∀ r, r ≠ W → ∑ v, q r v = 1) : total K {W} q = ∑ v, q W v := by
  have h : ∀ x : R → V, ∀ r ∈ ({W} : Finset R), ∀ s ∈ ({W} : Finset R),
      ¬ K r (x r) s (x s) := by
    intro x r hr s hs h
    rw [mem_singleton] at hr hs
    exact hne h (hr.trans hs.symm)
  unfold total
  simp only [ite_eq_left (h _), mul_one]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_single W (fun r _ hr ↦ hq r hr) fun h ↦ absurd (mem_univ W) h

end OneFreeRow
