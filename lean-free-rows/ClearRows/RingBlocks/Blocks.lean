module

public import ClearRows.RingBlocks.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The blocks

For `n ≥ 4` the cycle is cut into intervals of four rows and one interval of four to seven rows.
The first block starts at the row `t`. For `n = 3` there is one block.

* `exists_start`: for a suitable `t` there are enough defects.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset

variable {n : ℕ} [NeZero n]

/-- The block of the row `i`, if the first block starts at `t`. -/
def block (t i : ZMod n) : ℕ := min ((i - t).val / 4) (n / 4 - 1)

lemma size_le (t : ZMod n) (j : ℕ) : #(rows (block t) j) ≤ 7 := by
  have h1 : #(rows (block t) j) ≤ #(Ico (4 * j) (4 * j + 7)) := by
    refine card_le_card_of_injOn (fun i ↦ (i - t).val) (fun i hi ↦ ?_)
      fun i _ k _ h ↦ sub_left_injective (ZMod.val_injective n h)
    have h2 := mem_rows.mp (mem_coe.mp hi)
    have h3 := ZMod.val_lt (i - t)
    rw [block] at h2
    simp only [coe_Ico, Set.mem_Ico]
    omega
  simpa using h1

lemma le_size (h4 : 4 ≤ n) (t i : ZMod n) : 4 ≤ #(rows (block t) (block t i)) := by
  have hj : block t i ≤ n / 4 - 1 := min_le_right _ _
  have val {k : ℕ} (hk : k < 4) : ((4 * block t i + k : ℕ) : ZMod n).val = 4 * block t i + k :=
    ZMod.val_natCast_of_lt (by omega)
  rw [← card_range 4]
  refine card_le_card_of_injOn (fun k ↦ t + (4 * block t i + k : ℕ)) (fun k hk ↦ ?_)
    fun k hk l hl h ↦ ?_
  · have hk := mem_range.mp (mem_coe.mp hk)
    refine mem_coe.mpr (mem_rows.mpr ?_)
    rw [block, add_sub_cancel_left, val hk]
    omega
  · have hk := mem_range.mp (mem_coe.mp hk)
    have hl := mem_range.mp (mem_coe.mp hl)
    have := congrArg ZMod.val (add_left_cancel h)
    rw [val hk, val hl] at this
    omega

/-- The number of cuts. -/
lemma card_cuts (h4 : 4 ≤ n) (p : ZMod n) :
    4 * #{t : ZMod n | block t (p + 1) ≠ block t p} ≤ n := by
  have h1 : #{t : ZMod n | block t (p + 1) ≠ block t p} ≤ #(range (n / 4)) := by
    refine card_le_card_of_injOn (fun t ↦ block t p) (fun t _ ↦ ?_) fun t ht s hs h ↦ ?_
    · have : block t p ≤ n / 4 - 1 := min_le_right _ _
      exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
    · have ht := (mem_filter.mp (mem_coe.mp ht)).2
      have hs := (mem_filter.mp (mem_coe.mp hs)).2
      have next (t : ZMod n) : (p + 1 - t).val =
          if (p - t).val + 1 = n then 0 else (p - t).val + 1 := by
        have h1 := ZMod.val_lt (p - t)
        rw [show p + 1 - t = p - t + 1 by ring, ZMod.val_add, ZMod.val_one'' (by omega)]
        split_ifs with h2
        · rw [h2, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have e : (p - t).val = (p - s).val := by
        dsimp only at h
        have h1 := ZMod.val_lt (p - t)
        have h2 := ZMod.val_lt (p - s)
        simp only [block, next] at ht hs h
        split_ifs at ht hs <;> omega
      exact sub_right_injective (ZMod.val_injective n e)
  rw [card_range] at h1
  omega

variable {f : ZMod n → ℝ}

/-- The number of defects at a place. -/
lemma sum_defects (β : ZMod n → ℕ) (f : ZMod n → ℝ) :
    ∑ s ∈ setA β, f s.1 + ∑ s ∈ setB β, f s.1 =
      ∑ p, f p * ((if β (p + 1) = β p then 2 else 0) +
        if β (p + 1) = β p ∧ β (p - 1) = β p then 1 else 0) := by
  rw [setA, setB, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Fintype.sum_bool]
  by_cases h1 : β (p + 1) = β p <;> by_cases h2 : β (p - 1) = β p <;> simp [h1, h2] <;> ring

/-- **The choice of the cuts.** -/
theorem exists_start (h4 : 4 ≤ n) (hf : ∀ p, 0 ≤ f p) : ∃ t : ZMod n,
    2 * ∑ p, f p ≤ ∑ s ∈ setA (block t), f s.1 + ∑ s ∈ setB (block t), f s.1 := by
  suffices h : ∑ _t : ZMod n, 2 * ∑ p, f p ≤
      ∑ t : ZMod n, (∑ s ∈ setA (block t), f s.1 + ∑ s ∈ setB (block t), f s.1) by
    obtain ⟨t, -, ht⟩ := exists_le_of_sum_le univ_nonempty h
    exact ⟨t, ht⟩
  simp only [sum_defects]
  rw [sum_comm, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sum, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← mul_sum]
  have h1 : (2 * n : ℝ) ≤ ∑ t : ZMod n, ((if block t (p + 1) = block t p then 2 else 0) +
      if block t (p + 1) = block t p ∧ block t (p - 1) = block t p then 1 else 0) := by
    have c1 : (4 * #{t : ZMod n | block t (p + 1) ≠ block t p} : ℝ) ≤ n := by
      exact_mod_cast card_cuts h4 p
    have c2 : (4 * #{t : ZMod n | block t (p - 1 + 1) ≠ block t (p - 1)} : ℝ) ≤ n := by
      exact_mod_cast card_cuts h4 (p - 1)
    rw [sub_add_cancel] at c2
    have h2 : ∑ t : ZMod n, ((3 : ℝ) - 3 * (if block t (p + 1) ≠ block t p then 1 else 0) -
        if block t p ≠ block t (p - 1) then 1 else 0) ≤
          ∑ t : ZMod n, ((if block t (p + 1) = block t p then 2 else 0) +
            if block t (p + 1) = block t p ∧ block t (p - 1) = block t p then 1 else 0) := by
      refine sum_le_sum fun t _ ↦ ?_
      simp only [ne_comm (a := block t p)]
      by_cases h1 : block t (p + 1) = block t p <;> by_cases h2 : block t (p - 1) = block t p <;>
        simp [h1, h2] <;> norm_num
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_boole, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul] at h2
    linarith
  calc n * (2 * f p) = f p * (2 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hf p)

/-- Three rows are one block. -/
lemma sum_three (h3 : n = 3) (t : ZMod n) : ∑ s ∈ setA (block t), f s.1 = 2 * ∑ p, f p := by
  have h1 (i : ZMod n) : block t i = 0 := by
    rw [block]
    omega
  have h2 : setA (block t) = univ := by
    ext s
    simp [setA, h1]
  rw [h2, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun p _ ↦ by simp [two_mul]

end ClearRows.RingBlocks
