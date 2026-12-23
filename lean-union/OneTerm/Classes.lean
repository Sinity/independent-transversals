module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Classes

Let every row `i : Fin n` have one label in every class `c : ι`, with weight `t i c`. Labels of
different rows are in conflict if they are in the same class. We express the probability of no
conflict and the union term by the matrix `t`.
-/

public section

namespace OneTerm

open Finset

variable {n : ℕ} {ι : Type*}

/-- Labels are in conflict if they are in the same class and in different rows. -/
@[expose] def classes (n : ℕ) (ι : Type*) : SimpleGraph (Σ _ : Fin n, ι) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 = v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable [Fintype ι]

open scoped Classical in
theorem prob_classes (t : Fin n → ι → ℝ) :
    ∑ x : Fin n → ι with ∀ i j, i ≠ j → ¬ (classes n ι).Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, t i (x i) =
      ∑ x : Fin n → ι with Function.Injective x, ∏ i, t i (x i) := by
  refine sum_congr (filter_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne ⟨hne, hij⟩,
    fun h i j hne hadj ↦ hne (h hadj.2)⟩

open scoped Classical in
theorem union_classes (t : Fin n → ι → ℝ) {i j : Fin n} (hij : i ≠ j) (c : ι) :
    ∑ z : (Σ _ : Fin n, ι) with (z.1 ≠ i ∧ (classes n ι).Adj ⟨i, c⟩ z) ∨
      (z.1 ≠ j ∧ (classes n ι).Adj ⟨j, c⟩ z), t z.1 z.2 = ∑ l, t l c := by
  rw [sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_eq_single c]
  · refine ite_eq_left ?_
    by_cases h : l = i
    · exact .inr ⟨h ▸ hij, h ▸ hij.symm, rfl⟩
    · exact .inl ⟨h, Ne.symm h, rfl⟩
  · intro d hd
    refine ite_eq_right ?_
    rintro (h | h)
    exacts [hd h.2.2.symm, hd h.2.2.symm]

open scoped Classical in
theorem term_classes (t : Fin n → ι → ℝ) :
    ∑ i, ∑ j with i ≠ j, ∑ x : ι, ∑ x' : ι, ∑ y : ι with (classes n ι).Adj ⟨i, x⟩ ⟨j, y⟩ ∧
      (classes n ι).Adj ⟨i, x'⟩ ⟨j, y⟩, t i x * t i x' * t j y *
        (1 - ∑ z : (Σ _ : Fin n, ι) with (z.1 ≠ i ∧ (classes n ι).Adj ⟨i, x⟩ z) ∨
          (z.1 ≠ j ∧ (classes n ι).Adj ⟨j, y⟩ z), t z.1 z.2) =
      ∑ c, ((∑ i, t i c ^ 2) * (∑ i, t i c) - ∑ i, t i c ^ 3) * (1 - ∑ i, t i c) := by
  have h : ∀ i j, i ≠ j → ∑ x : ι, ∑ x' : ι, ∑ y : ι with (classes n ι).Adj ⟨i, x⟩ ⟨j, y⟩ ∧
      (classes n ι).Adj ⟨i, x'⟩ ⟨j, y⟩, t i x * t i x' * t j y *
        (1 - ∑ z : (Σ _ : Fin n, ι) with (z.1 ≠ i ∧ (classes n ι).Adj ⟨i, x⟩ z) ∨
          (z.1 ≠ j ∧ (classes n ι).Adj ⟨j, y⟩ z), t z.1 z.2) =
      ∑ c, t i c ^ 2 * t j c * (1 - ∑ l, t l c) := by
    intro i j hij
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_eq_single x, sum_filter, Fintype.sum_eq_single x]
    · rw [ite_eq_left ⟨⟨hij, rfl⟩, hij, rfl⟩, union_classes t hij]
      ring
    · exact fun y hy ↦ ite_eq_right fun h ↦ hy h.1.2.symm
    · intro x' hx'
      refine sum_eq_zero fun y hy ↦ ?_
      have hy := (mem_filter.mp hy).2
      exact (hx' (hy.2.2.trans hy.1.2.symm)).elim
  rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ h i j (mem_filter.mp hj).2]
  simp only [sum_comm (t := (univ : Finset ι))]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [← sum_mul, ← mul_sum]
  refine congrArg (· * _) ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : ∑ j with i ≠ j, t j c = ∑ j, t j c - t i c := by
    rw [← add_sum_erase univ _ (mem_univ i), add_sub_cancel_left]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [eq_comm]
  rw [h]
  ring

end OneTerm
