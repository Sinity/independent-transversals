module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A recursion over sets of blocks

`Z S` is the weight of the choices without conflicts in a set `S` of independent blocks. A new block
`j` multiplies it by `1 + g j`, up to the conflicts `U j j / 2` inside `j` and `U j k` with the old
blocks `k`. If these are few, `Z` is bounded below by an exponential function (`exp_le`).
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset

variable {ι : Type*} [DecidableEq ι] {Z : Finset ι → ℝ} {U : ι → ι → ℝ} {g : ι → ℝ}

/-- The hypotheses of the recursion. -/
structure Recursion (Z : Finset ι → ℝ) (U : ι → ι → ℝ) (g : ι → ℝ) : Prop where
  empty : Z ∅ = 1
  symm : ∀ j k, U j k = U k j
  nonneg : ∀ j k, 0 ≤ U j k
  gain_nonneg : ∀ j, 0 ≤ g j
  gain_le : ∀ j, g j ≤ 3 / 100
  few : ∀ j S, j ∉ S → U j j / 2 + ∑ k ∈ S, U j k ≤ 1 / 10
  step : ∀ j S, j ∉ S →
    (1 + g j - U j j / 2) * Z S - ∑ k ∈ S, U j k * Z (S.erase k) ≤ Z (insert j S)

lemma Recursion.pos_and_le (h : Recursion Z U g) (S : Finset ι) :
    0 < Z S ∧ ∀ k ∈ S, 7 / 8 * Z (S.erase k) ≤ Z S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have key : ∀ k ∈ S, 0 < Z (S.erase k) ∧ 7 / 8 * Z (S.erase k) ≤ Z S := by
      intro k hk
      obtain ⟨h1, h2⟩ := ih _ (erase_ssubset hk)
      have h3 := h.step k _ (notMem_erase k S)
      rw [insert_erase hk] at h3
      have h4 : ∑ l ∈ S.erase k, U k l * Z ((S.erase k).erase l) ≤
          (∑ l ∈ S.erase k, U k l) * (8 / 7 * Z (S.erase k)) := by
        rw [sum_mul]
        exact sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (by linarith [h2 l hl])
          (h.nonneg k l)
      have h5 := h.few k _ (notMem_erase k S)
      have h6 := h.nonneg k k
      have h7 := h.gain_nonneg k
      refine ⟨h1, ?_⟩
      nlinarith
    refine ⟨?_, fun k hk ↦ (key k hk).2⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · rw [h.empty]
      exact one_pos
    · linarith [key k hk]

/-- One factor of the bound. -/
lemma exp_le_factor {x d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3 / 100) (hd : 0 ≤ d) (hd' : d ≤ 1 / 10) :
    Real.exp (19 / 20 * x - 4 / 3 * d) ≤ 1 + x - 8 / 7 * d := by
  have h1 := Real.add_one_le_exp (-(19 / 20 * x - 4 / 3 * d))
  rw [Real.exp_neg] at h1
  have h2 := Real.exp_pos (19 / 20 * x - 4 / 3 * d)
  have h3 : 0 < -(19 / 20 * x - 4 / 3 * d) + 1 := by linarith
  have h4 : (-(19 / 20 * x - 4 / 3 * d) + 1) * Real.exp (19 / 20 * x - 4 / 3 * d) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 h2.le
    rwa [inv_mul_cancel₀ h2.ne'] at this
  have h5 : 1 ≤ (-(19 / 20 * x - 4 / 3 * d) + 1) * (1 + x - 8 / 7 * d) := by
    nlinarith [mul_nonneg hx hd, mul_nonneg hx (sub_nonneg.mpr hx'),
      mul_nonneg hd (sub_nonneg.mpr hd')]
  exact le_of_mul_le_mul_left (h4.trans h5) h3

/-- **The lower bound.** -/
theorem Recursion.exp_le (h : Recursion Z U g) (S : Finset ι) :
    Real.exp (19 / 20 * ∑ j ∈ S, g j - 2 / 3 * ∑ j ∈ S, ∑ k ∈ S, U j k) ≤ Z S := by
  induction S using Finset.induction_on with
  | empty => simp [h.empty]
  | insert j S hj ih =>
    obtain ⟨h1, h2⟩ := h.pos_and_le S
    have h3 := h.step j S hj
    have h4 : ∑ k ∈ S, U j k * Z (S.erase k) ≤ (∑ k ∈ S, U j k) * (8 / 7 * Z S) := by
      rw [sum_mul]
      exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by linarith [h2 k hk]) (h.nonneg j k)
    have h5 := h.few j S hj
    have h6 := h.nonneg j j
    have h7 : 0 ≤ ∑ k ∈ S, U j k := sum_nonneg fun k _ ↦ h.nonneg j k
    have h8 := exp_le_factor (h.gain_nonneg j) (h.gain_le j) (add_nonneg (half_pos_nonneg h6) h7) h5
    have e : 19 / 20 * ∑ j ∈ insert j S, g j -
        2 / 3 * ∑ l ∈ insert j S, ∑ k ∈ insert j S, U l k =
        (19 / 20 * g j - 4 / 3 * (U j j / 2 + ∑ k ∈ S, U j k)) +
          (19 / 20 * ∑ j ∈ S, g j - 2 / 3 * ∑ l ∈ S, ∑ k ∈ S, U l k) := by
      simp only [sum_insert hj, sum_add_distrib, h.symm _ j]
      ring
    rw [e, Real.exp_add]
    calc _ ≤ (1 + g j - 8 / 7 * (U j j / 2 + ∑ k ∈ S, U j k)) * Z S :=
          mul_le_mul h8 ih (Real.exp_pos _).le ((Real.exp_pos _).le.trans h8)
      _ ≤ Z (insert j S) := by nlinarith
where
  half_pos_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x / 2 := by linarith

end ClearRows.RingBlocks
