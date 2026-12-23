module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# At least thirteen rows

Nine rows have the weight `1 / 8` in each of eight classes, so two of them always share a class.
Two pairs of rows have the weight `1 / 3` in each of three classes of their own. Every other row
consists of one label without conflicts. There is no choice without conflict, and the union term is
not negative.
-/

public section

namespace OneTerm.Many

open Finset

/-- The weights in the first thirteen rows. -/
private def core (i : ℕ) (c : Fin 14) : ℚ :=
  if i < 9 then if c.1 < 8 then 1 / 8 else 0
  else if i < 11 then if 8 ≤ c.1 ∧ c.1 < 11 then 1 / 3 else 0
  else if i < 13 then if 11 ≤ c.1 then 1 / 3 else 0
  else 0

/-- The weights in all rows. -/
@[expose] def weight (n : ℕ) (i : Fin n) : Fin 14 ⊕ Fin n → ℝ
  | .inl c => ((if i.1 < 9 then if c.1 < 8 then 1 / 8 else 0
      else if i.1 < 11 then if 8 ≤ c.1 ∧ c.1 < 11 then 1 / 3 else 0
      else if i.1 < 13 then if 11 ≤ c.1 then 1 / 3 else 0
      else 0 : ℚ) : ℝ)
  | .inr j => if 13 ≤ i.1 ∧ i = j then 1 else 0

variable {n : ℕ}

private theorem weight_inl (i : Fin n) (c : Fin 14) : weight n i (.inl c) = (core i c : ℝ) := rfl

private theorem weight_inr (i j : Fin n) :
    weight n i (.inr j) = if 13 ≤ i.1 ∧ i = j then 1 else 0 := rfl

private theorem core_nonneg (i : ℕ) (c : Fin 14) : 0 ≤ core i c := by
  unfold core
  split_ifs <;> norm_num

private theorem core_eq_zero {i : ℕ} (hi : 13 ≤ i) (c : Fin 14) : core i c = 0 := by
  unfold core
  rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]

private theorem sum_core {i : ℕ} (hi : i < 13) : ∑ c, core i c = 1 := by
  revert i
  decide +kernel

theorem weight_nonneg (i : Fin n) (c) : 0 ≤ weight n i c := by
  rcases c with c | j
  · rw [weight_inl]
    exact_mod_cast core_nonneg i c
  · rw [weight_inr]
    split_ifs <;> norm_num

theorem sum_weight (i : Fin n) : ∑ c, weight n i c = 1 := by
  simp only [Fintype.sum_sum_type, weight_inl, weight_inr]
  by_cases hi : i.1 < 13
  · have h : ∀ j : Fin n, ¬ (13 ≤ i.1 ∧ i = j) := fun j h ↦ by lia
    simp only [h, ite_false, sum_const_zero, add_zero]
    exact_mod_cast sum_core hi
  · simp [core_eq_zero (not_lt.mp hi), not_lt.mp hi]

theorem prob_eq_zero (hn : 13 ≤ n) (x : Fin n → Fin 14 ⊕ Fin n) (hx : Function.Injective x) :
    ∏ i, weight n i (x i) = 0 := by
  by_contra h
  have h0 := prod_ne_zero_iff.mp h
  have h1 : ∀ i : Fin 9, ∃ c : Fin 8, x ⟨i, by lia⟩ = .inl ⟨c, by lia⟩ := by
    intro i
    have h2 := h0 ⟨i, by lia⟩ (mem_univ _)
    rcases hc : x ⟨i, by lia⟩ with c | j
    · rw [hc, weight_inl, core, ite_eq_left i.2] at h2
      by_cases h3 : c.1 < 8
      · exact ⟨⟨c, h3⟩, rfl⟩
      · rw [ite_eq_right h3] at h2
        exact (h2 Rat.cast_zero).elim
    · rw [hc, weight_inr, ite_eq_right fun h ↦ by have := h.1; have := i.2; simp at *; lia] at h2
      exact (h2 rfl).elim
  choose g hg using h1
  have h2 : Function.Injective g := fun i j hij ↦ by
    have h3 := hx ((hg i).trans ((congrArg (fun c : Fin 8 ↦ (.inl ⟨c, by lia⟩ : Fin 14 ⊕ Fin n))
      hij).trans (hg j).symm))
    exact Fin.ext (Fin.mk.inj_iff.mp h3)
  simpa using Fintype.card_le_of_injective g h2

private theorem sum_pow_inl (hn : 13 ≤ n) (c : Fin 14) {k : ℕ} (hk : k ≠ 0) :
    ∑ i, weight n i (.inl c) ^ k = ((∑ i ∈ range 13, core i c ^ k : ℚ) : ℝ) := by
  simp only [weight_inl]
  rw [Fin.sum_univ_eq_sum_range fun i ↦ (core i c : ℝ) ^ k,
    ← sum_subset (range_subset_range.mpr hn)]
  · simp only [Rat.cast_sum, Rat.cast_pow]
  · intro i _ hi
    rw [core_eq_zero (not_lt.mp fun h ↦ hi (mem_range.mpr h)), Rat.cast_zero, zero_pow hk]

private theorem sum_pow_inr (j : Fin n) {k : ℕ} (hk : k ≠ 0) :
    ∑ i, weight n i (.inr j) ^ k = if 13 ≤ j.1 then 1 else 0 := by
  simp only [weight_inr]
  rw [Fintype.sum_eq_single j fun i hi ↦ by rw [ite_eq_right fun h ↦ hi h.2, zero_pow hk]]
  by_cases h : 13 ≤ j.1 <;> simp [h, hk]

/-- The union term is not negative. -/
theorem term_nonneg (hn : 13 ≤ n) :
    0 ≤ ∑ c, ((∑ i, weight n i c ^ 2) * (∑ i, weight n i c) - ∑ i, weight n i c ^ 3) *
      (1 - ∑ i, weight n i c) := by
  have h1 : ∀ c, ∑ i, weight n i c = ∑ i, weight n i c ^ 1 := fun c ↦ by simp only [pow_one]
  simp only [h1, Fintype.sum_sum_type, sum_pow_inl hn _ two_ne_zero, sum_pow_inl hn _ one_ne_zero,
    sum_pow_inl hn _ three_ne_zero, sum_pow_inr _ two_ne_zero, sum_pow_inr _ one_ne_zero,
    sum_pow_inr _ three_ne_zero]
  have h2 : (0 : ℚ) ≤ ∑ c : Fin 14, ((∑ i ∈ range 13, core i c ^ 2) *
      (∑ i ∈ range 13, core i c ^ 1) - ∑ i ∈ range 13, core i c ^ 3) *
        (1 - ∑ i ∈ range 13, core i c ^ 1) := by
    decide +kernel
  refine add_nonneg (by exact_mod_cast h2) (sum_nonneg fun j _ ↦ ?_)
  split_ifs <;> norm_num

end OneTerm.Many
