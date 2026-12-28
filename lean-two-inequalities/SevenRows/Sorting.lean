module

public import Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import SevenRows.Reciprocal

/-!
# The reciprocal inequality from five bounds for all numberings of the rows

`second_of_bounds`: if weighted sums of the seven deletion counts satisfy five lower bounds for every
numbering of the rows, the second inequality holds.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SevenRows

variable {R : Type*} [Fintype R]

/-- A numbering of the rows by increasing values. -/
lemma exists_monotone (hc : Fintype.card R = 7) (Z : R → ℝ) :
    ∃ e : R ≃ Fin 7, Monotone fun i ↦ Z (e.symm i) := by
  let e₀ : R ≃ Fin 7 := Fintype.equivFinOfCardEq hc
  refine ⟨e₀.trans (Tuple.sort fun i ↦ Z (e₀.symm i)).symm, ?_⟩
  exact Tuple.monotone_sort fun i ↦ Z (e₀.symm i)

lemma sum_weights (Z : R → ℝ) (w : Fin 7 → ℕ) (e : R ≃ Fin 7) :
    ∑ r, (w (e r) : ℝ) * Z r = ∑ i, (w i : ℝ) * Z (e.symm i) := by
  rw [← Equiv.sum_comp e fun i ↦ (w i : ℝ) * Z (e.symm i)]
  simp only [Equiv.symm_apply_apply]

/-- **The second inequality from five bounds.** -/
theorem second_of_bounds (hc : Fintype.card R = 7) (Z : R → ℝ)
    (h2 : ∀ e : R ≃ Fin 7, ((2 : ℕ) : ℝ) ≤ ∑ r, ((![1, 0, 0, 0, 0, 0, 0] (e r) : ℕ) : ℝ) * Z r)
    (h20 : ∀ e : R ≃ Fin 7, ((20 : ℕ) : ℝ) ≤ ∑ r, ((![4, 1, 0, 0, 0, 0, 0] (e r) : ℕ) : ℝ) * Z r)
    (h18 : ∀ e : R ≃ Fin 7, ((18 : ℕ) : ℝ) ≤ ∑ r, ((![1, 1, 1, 0, 0, 0, 0] (e r) : ℕ) : ℝ) * Z r)
    (h42 : ∀ e : R ≃ Fin 7, ((42 : ℕ) : ℝ) ≤ ∑ r, ((![0, 1, 1, 1, 1, 1, 1] (e r) : ℕ) : ℝ) * Z r)
    (h60 : ∀ e : R ≃ Fin 7, ((60 : ℕ) : ℝ) ≤ ∑ r, ((![4, 1, 1, 1, 1, 1, 0] (e r) : ℕ) : ℝ) * Z r) :
    (∀ r, 0 < Z r) ∧ ∑ r, 1 / Z r ≤ 1 := by
  obtain ⟨e, mono⟩ := exists_monotone hc Z
  have m (i j : Fin 7) (h : i ≤ j) : Z (e.symm i) ≤ Z (e.symm j) := mono h
  have k2 := h2 e
  have k20 := h20 e
  have k18 := h18 e
  have k60 := h60 e
  have k42 := h42 (e.trans (Equiv.swap 0 6))
  simp only [sum_weights, Fin.sum_univ_seven, Equiv.symm_trans_apply, Equiv.symm_swap] at k2 k20 k18 k60 k42
  have s0 : Equiv.swap (0 : Fin 7) 6 0 = 6 := by decide
  have s1 : Equiv.swap (0 : Fin 7) 6 1 = 1 := by decide
  have s2 : Equiv.swap (0 : Fin 7) 6 2 = 2 := by decide
  have s3 : Equiv.swap (0 : Fin 7) 6 3 = 3 := by decide
  have s4 : Equiv.swap (0 : Fin 7) 6 4 = 4 := by decide
  have s5 : Equiv.swap (0 : Fin 7) 6 5 = 5 := by decide
  have s6 : Equiv.swap (0 : Fin 7) 6 6 = 0 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6] at k42
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at k2 k20 k18 k60 k42
  constructor
  · intro r
    have := m 0 (e r) (Fin.zero_le _)
    rw [Equiv.symm_apply_apply] at this
    linarith
  · rw [← Equiv.sum_comp e.symm, Fin.sum_univ_seven]
    exact reciprocal_le k2 (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide))
      (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) (by linarith) (by linarith)
      (by linarith) (by linarith)

end SevenRows
