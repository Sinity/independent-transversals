module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filling the rows in a given order

Every label of row `j` has at most `D j i * d` neighbours in row `i`. If the rows are filled in
increasing order of `ρ`, row `i` has at least `d * (2 - ∑ D j i)` free labels, where the sum is over
the rows `j` filled before.
-/

public section

namespace DiffuseRows

open Finset
open scoped Classical

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The choices of one label from each row without conflicts between the rows in `A`. -/
@[expose] noncomputable def free (G : SimpleGraph (Σ r, L r)) (A : Finset R) :
    Finset (∀ r, L r) :=
  {x | ∀ r ∈ A, ∀ s ∈ A, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}

/-- Drawing the label of row `i` a second time. -/
private theorem sum_update (i : R) (f : (∀ r, L r) → ℝ) :
    ∑ x, ∑ a, f (Function.update x i a) = Fintype.card (L i) * ∑ x, f x := by
  let e : ((∀ r, L r) × L i) ≃ ((∀ r, L r) × L i) :=
    Function.Involutive.toPerm (fun p ↦ (Function.update p.1 i p.2, p.1 i)) fun p ↦ by simp
  calc ∑ x, ∑ a, f (Function.update x i a) = ∑ p, f (e p).1 :=
        (Fintype.sum_prod_type fun p ↦ f (e p).1).symm
    _ = ∑ p : (∀ r, L r) × L i, f p.1 := e.sum_comp fun p ↦ f p.1
    _ = _ := by simp [Fintype.sum_prod_type, mul_sum]

private theorem free_step (G : SimpleGraph (Σ r, L r)) {A : Finset R} {i : R} (hi : i ∉ A)
    {x : ∀ r, L r} (hx : x ∈ free G A) (a : L i) :
    1 - ∑ j ∈ A, (if G.Adj ⟨j, x j⟩ ⟨i, a⟩ then 1 else 0 : ℝ)
      ≤ if Function.update x i a ∈ free G (insert i A) then 1 else 0 := by
  have h0 : ∀ j ∈ A, (0 : ℝ) ≤ if G.Adj ⟨j, x j⟩ ⟨i, a⟩ then 1 else 0 := fun j _ ↦ by
    split_ifs <;> norm_num
  split_ifs with h
  · linarith [sum_nonneg h0]
  obtain ⟨j, hj, hadj⟩ : ∃ j ∈ A, G.Adj ⟨j, x j⟩ ⟨i, a⟩ := by
    by_contra! hn
    refine h (mem_filter.mpr ⟨mem_univ _, fun r hr s hs hrs ↦ ?_⟩)
    have old : ∀ r ∈ A, Function.update x i a r = x r := fun r hr ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hr hi) _ _
    rcases mem_insert.mp hr with rfl | hr' <;> rcases mem_insert.mp hs with rfl | hs'
    · exact absurd rfl hrs
    · rw [Function.update_self, old s hs']
      exact fun h ↦ hn s hs' h.symm
    · rw [Function.update_self, old r hr']
      exact hn r hr'
    · rw [old r hr', old s hs']
      exact (mem_filter.mp hx).2 r hr' s hs' hrs
  have := single_le_sum h0 hj
  rw [ite_eq_left hadj] at this
  linarith

/-- At least `d ^ n * ∏ i, (2 - ∑ D j i)` choices are free of conflicts, where the sum is over the
rows `j` before `i`. -/
theorem prod_le_card_free {α : Type*} [LinearOrder α] {ρ : R → α} (hρ : Function.Injective ρ)
    (G : SimpleGraph (Σ r, L r)) {d : ℕ} (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (le_two : ∀ i, ∑ j with ρ j < ρ i, D j i ≤ 2) :
    (d : ℝ) ^ Fintype.card R * ∏ i, (2 - ∑ j with ρ j < ρ i, D j i) ≤ #(free G univ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  suffices h : ∀ A : Finset R, (2 * d : ℝ) ^ Fintype.card R *
      ∏ i ∈ A, ((2 - ∑ j with ρ j < ρ i, D j i) / 2) ≤ #(free G A) by
    refine le_of_eq_of_le ?_ (h univ)
    rw [prod_div_distrib, prod_const, card_univ, mul_pow]
    field_simp
  intro A
  induction A using Finset.induction_on_max_value ρ with
  | empty => simp [free, size]
  | insert i A hi hmax ih =>
    have step : (#(free G A) : ℝ) * (2 * d - (∑ j with ρ j < ρ i, D j i) * d)
        ≤ 2 * d * #(free G (insert i A)) := by
      have key : ∀ x, (if x ∈ free G A then 1 else 0 : ℝ) *
          (2 * d - (∑ j with ρ j < ρ i, D j i) * d)
          ≤ ∑ a, if Function.update x i a ∈ free G (insert i A) then 1 else 0 := by
        intro x
        split_ifs with hx
        · refine le_trans ?_ (sum_le_sum fun a _ ↦ free_step G hi hx a)
          rw [sum_sub_distrib, sum_comm, sum_const, card_univ, size, nsmul_eq_mul, one_mul]
          push_cast
          rw [mul_one, sum_mul]
          refine sub_le_sub_left (le_trans (sum_le_sum fun j hj ↦ ?_)
            (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
              fun j _ _ ↦ mul_nonneg (nonneg j i) hd'.le)) _
          · rw [sum_boole]
            exact links j i (ne_of_mem_of_not_mem hj hi) (x j)
          · exact mem_filter.mpr ⟨mem_univ _,
              lt_of_le_of_ne (hmax j hj) (hρ.ne (ne_of_mem_of_not_mem hj hi))⟩
        · rw [zero_mul]
          exact sum_nonneg fun a _ ↦ by split_ifs <;> norm_num
      have h := sum_le_sum fun x (_ : x ∈ univ) ↦ key x
      rw [sum_update i fun x ↦ if x ∈ free G (insert i A) then 1 else 0, ← sum_mul, size] at h
      simpa using h
    rw [prod_insert hi]
    have h := mul_le_mul_of_nonneg_right ih
      (div_nonneg (sub_nonneg.mpr (le_two i)) zero_le_two)
    have h' : (#(free G A) : ℝ) * ((2 - ∑ j with ρ j < ρ i, D j i) / 2)
        ≤ #(free G (insert i A)) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * d)
      linarith
    linarith

end DiffuseRows
