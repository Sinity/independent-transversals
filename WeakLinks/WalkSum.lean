module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Sums over paths and closed walks

Every step of a path or walk has a nonnegative weight `M y z`, and all row and column sums of `M`
are at most `K`. `sum_path_le` bounds the sum over all paths that are in a given set at a given
time. In `sum_walk_le` the path is closed by one more step, which has a small weight.
-/

@[expose] public section

namespace WeakLinks

open Finset

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The paths with `n` steps that are in `X` at time `q`. A step at an end of the path is summed
first, with a row sum or a column sum. -/
theorem sum_path_le {M : Z → Z → ℝ} (hM : ∀ y z, 0 ≤ M y z) {K : ℝ} (hK : 0 ≤ K)
    (row : ∀ y, ∑ z, M y z ≤ K) (col : ∀ z, ∑ y, M y z ≤ K) (X : Finset Z) (n : ℕ) :
    ∀ q : Fin (n + 1), ∑ c : Fin (n + 1) → Z,
      (if c q ∈ X then 1 else 0) * ∏ j : Fin n, M (c j.castSucc) (c j.succ) ≤ #X * K ^ n := by
  have nonneg : ∀ {l : ℕ} (c : Fin (l + 1) → Z) (q : Fin (l + 1)), (0 : ℝ) ≤
      (if c q ∈ X then 1 else 0) * ∏ j : Fin l, M (c j.castSucc) (c j.succ) := fun c q ↦
    mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun _ _ ↦ hM _ _)
  induction n with
  | zero =>
    intro q
    obtain rfl := Fin.fin_one_eq_zero q
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ (fun z ↦ if z ∈ X then (1 : ℝ) else 0)
      fun c ↦ ?_).trans_le ?_
    · simp
    · simp
  | succ n ih =>
    intro q
    rcases Fin.eq_castSucc_or_eq_last q with ⟨q, rfl⟩ | rfl
    · calc _ = ∑ c : Fin (n + 1) → Z, ((if c q ∈ X then 1 else 0) *
              ∏ j : Fin n, M (c j.castSucc) (c j.succ)) * ∑ z, M (c (Fin.last n)) z := by
            rw [← (Fin.snocEquiv fun _ ↦ Z).sum_comp, Fintype.sum_prod_type_right]
            refine sum_congr rfl fun c _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun z _ ↦ ?_
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.succ_castSucc,
              Fin.succ_last, Fin.snoc_last, mul_assoc]
        _ ≤ ∑ c : Fin (n + 1) → Z, ((if c q ∈ X then 1 else 0) *
              ∏ j : Fin n, M (c j.castSucc) (c j.succ)) * K :=
            sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (row _) (nonneg c q)
        _ ≤ _ := by
            rw [← sum_mul, pow_succ, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (ih q) hK
    · calc _ = ∑ c : Fin (n + 1) → Z, ((if c (Fin.last n) ∈ X then 1 else 0) *
              ∏ j : Fin n, M (c j.castSucc) (c j.succ)) * ∑ z, M z (c 0) := by
            rw [← (Fin.consEquiv fun _ ↦ Z).sum_comp, Fintype.sum_prod_type_right]
            refine sum_congr rfl fun c _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun z _ ↦ ?_
            rw [Fin.prod_univ_succ]
            simp only [Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.succ_last, ← Fin.succ_castSucc,
              Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
            ring
        _ ≤ ∑ c : Fin (n + 1) → Z, ((if c (Fin.last n) ∈ X then 1 else 0) *
              ∏ j : Fin n, M (c j.castSucc) (c j.succ)) * K :=
            sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (col _) (nonneg c _)
        _ ≤ _ := by
            rw [← sum_mul, pow_succ, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (ih _) hK

/-- Closed walks through `c 0, a 1, c 1, …, a n, c n, a 0`. The last two steps, from `c n` to `a 0`
and from there to `c 0`, have total weight at most `e`. -/
theorem sum_walk_le {p u v : Z → Z → ℝ} (hp : ∀ y z, 0 ≤ p y z) (hu : ∀ y z, 0 ≤ u y z)
    {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e) (row : ∀ y, ∑ z, ∑ a, p y a * u a z ≤ K)
    (col : ∀ z, ∑ y, ∑ a, p y a * u a z ≤ K) (close : ∀ y z, ∑ a, p y a * v a z ≤ e)
    (X : Finset Z) (n : ℕ) (q : Fin (n + 1)) :
    ∑ c : Fin (n + 1) → Z, ∑ a : Fin (n + 1) → Z, (if c q ∈ X then 1 else 0) *
      (p (c (Fin.last n)) (a 0) * v (a 0) (c 0) *
        ∏ j : Fin n, p (c j.castSucc) (a j.succ) * u (a j.succ) (c j.succ)) ≤
      e * (#X * K ^ n) := by
  have hM : ∀ y z, 0 ≤ ∑ a, p y a * u a z := fun y z ↦
    sum_nonneg fun a _ ↦ mul_nonneg (hp _ _) (hu _ _)
  refine le_trans (sum_le_sum fun c _ ↦ ?_)
    ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (sum_path_le hM hK row col X n q) he))
  let f : Fin (n + 1) → Z → ℝ := Fin.cons (fun a ↦ p (c (Fin.last n)) a * v a (c 0))
    fun j a ↦ p (c j.castSucc) a * u a (c j.succ)
  have h := prod_univ_sum (fun _ ↦ univ) f
  rw [Fintype.piFinset_univ] at h
  simp only [Fin.prod_univ_succ, f, Fin.cons_zero, Fin.cons_succ] at h
  rw [← mul_sum, ← h, mul_left_comm]
  have hc : (0 : ℝ) ≤ if c q ∈ X then 1 else 0 := by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right (close _ _) (mul_nonneg hc (prod_nonneg fun _ _ ↦ hM _ _))

end WeakLinks
