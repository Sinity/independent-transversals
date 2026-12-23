module

public import ClearRows.Systems.Weights
import ClearRows.Blocked.Draw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two arbitrary rows that are often in conflict

The rows `o` and `o'` are arbitrary, and in all other rows each label has conflicts with one other
row only.

* `link_mul_le`: the bound for at least five rows, with the probability of a conflict between `o`
  and `o'` as a factor.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P : I → V → ℝ} {o o' : I}

/-- **The bound for two arbitrary rows.** -/
theorem link_mul_le (h0 : ∀ i v, 0 ≤ P i v) (h1 : ∀ i, ∑ v, P i v = 1) (h : o ≠ o')
    (one : SimpleRows G P ((univ.erase o).erase o')) (half : Half G P) (five : 5 ≤ Fintype.card I) :
    4 * link G P o o' * (2 / 2 ^ Fintype.card I) ≤
      ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  classical
  have ho' : o' ∈ univ.erase o := mem_erase.mpr ⟨h.symm, mem_univ o'⟩
  have ho : o ∈ univ.erase o' := mem_erase.mpr ⟨h, mem_univ o⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (univ.erase o).erase o' := ⟨_, rfl⟩
  have hc : #s + 2 = Fintype.card I := by
    have h2 := card_erase_add_one ho'
    have h3 := card_erase_add_one (mem_univ o)
    rw [← hs] at h2
    rw [card_univ] at h3
    omega
  rw [← hs] at one
  have m0 := fun j v ↦ rowLoad_nonneg (G := G) h0 j v
  -- The bound for two labels of the rows `o` and `o'`.
  have key (u v : V) (hu : P o u ≠ 0) (hv : P o' v ≠ 0) : 2 * (rowLoad G P o' u + rowLoad G P o v) ≤
      2 ^ #s * mean P (ok G (fun _ ↦ near G u ∪ near G v) s) := by
    have h2 := field_le (B := fun _ ↦ near G u ∪ near G v) h0 h1 one half (by omega) (by omega)
    rw [div_le_iff₀' (by positivity)] at h2
    refine le_trans ?_ ((le_max_right _ _).trans h2)
    have h3 : ∑ i ∈ s, ∑ y ∈ near G u ∪ near G v, P i y ≤
        ∑ i ∈ s, (rowLoad G P i u + rowLoad G P i v) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [← sum_near, ← sum_near, ← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun y _ ↦ h0 i y)
    have h4 := half.sum_le h0 hu (notMem_erase o univ)
    have h5 := half.sum_le h0 hv (notMem_erase o' univ)
    rw [← add_sum_erase _ _ ho', ← hs] at h4
    rw [← add_sum_erase _ _ ho, erase_right_comm, ← hs] at h5
    rw [sum_add_distrib] at h3
    linarith
  -- A label has at most half of its conflicts in one row.
  have part {i j : I} (hij : j ∈ univ.erase i) :
      ∑ u, P i u * rowLoad G P j u ≤
        2 * ∑ u, P i u * (rowLoad G P j u * (1 - rowLoad G P j u)) := by
    rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases hu : P i u = 0
    · simp [hu]
    have h2 := half.rowLoad_le h0 (ne_of_mem_erase hij).symm hu
    have h3 := mul_nonneg (h0 i u) (mul_nonneg (m0 j u) (by linarith : 0 ≤ 1 - 2 * rowLoad G P j u))
    linarith
  have lower : 2 * link G P o o' ≤ 2 ^ #s *
      ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
    rw [sum_eq_draw_two h1 h, ← hs, mul_sum _ _ ((2 : ℝ) ^ #s)]
    have h2 : ∑ u, ∑ v, P o u * P o' v * ((1 - conf G u v) *
        (2 * (rowLoad G P o' u + rowLoad G P o v))) =
          2 * ∑ u, P o u * (rowLoad G P o' u * (1 - rowLoad G P o' u)) +
            2 * ∑ v, P o' v * (rowLoad G P o v * (1 - rowLoad G P o v)) := by
      have h3 (u : V) : ∑ v, P o u * P o' v * ((1 - conf G u v) * (2 * rowLoad G P o' u)) =
          2 * (P o u * (rowLoad G P o' u * (1 - rowLoad G P o' u))) := by
        have e : 1 - rowLoad G P o' u = ∑ v, P o' v * (1 - conf G u v) := by
          simp only [mul_sub, mul_one, sum_sub_distrib, h1, rowLoad]
        rw [e, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun v _ ↦ by ring
      have h4 (v : V) : ∑ u, P o u * P o' v * ((1 - conf G u v) * (2 * rowLoad G P o v)) =
          2 * (P o' v * (rowLoad G P o v * (1 - rowLoad G P o v))) := by
        have e : 1 - rowLoad G P o v = ∑ u, P o u * (1 - conf G u v) := by
          simp only [mul_sub, mul_one, sum_sub_distrib, h1, rowLoad, conf_symm v]
        rw [e, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
      simp only [mul_add, sum_add_distrib]
      rw [mul_sum, mul_sum, ← sum_congr rfl fun u _ ↦ h3 u, ← sum_congr rfl fun v _ ↦ h4 v,
        sum_comm (f := fun v u ↦ P o u * P o' v * ((1 - conf G u v) * (2 * rowLoad G P o v)))]
    have h5 := part ho'
    have h6 := part ho
    change link G P o o' ≤ _ at h5
    change link G P o' o ≤ _ at h6
    rw [link_symm] at h6
    refine le_trans (by linarith) (h2.symm.le.trans (sum_le_sum fun u _ ↦ ?_))
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    by_cases hu : P o u = 0
    · simp [hu]
    by_cases hv : P o' v = 0
    · simp [hv]
    have h7 := mul_le_mul_of_nonneg_left (key u v hu hv)
      (mul_nonneg (mul_nonneg (h0 o u) (h0 o' v)) (sub_nonneg.mpr (conf_le_one (G := G) u v)))
    linarith
  rw [← hc, pow_add]
  have pos : (0 : ℝ) < 2 ^ #s := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

end ClearRows
