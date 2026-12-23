module

public import ClearRows.Links.Mu
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The highest coefficient of the matching polynomial

`top p s` is the sum over all matchings in `s` of the product of `-p i j` over the pairs.

* `sum_top`: the polynomial is a sum of such numbers over all sets of rows, where only the pairs
  that meet the set count.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I]

/-- The coefficient of `z ^ #s` in the matching polynomial. -/
noncomputable def top (p : I → I → ℝ) (s : Finset I) : ℝ := (mu p s).coeff #s

variable {p : I → I → ℝ} {s : Finset I}

lemma w_mul (f : ℝ[X]) : w * f = f + X * f := by
  rw [w_eq]
  ring

lemma two_u_mul (f : ℝ[X]) : 2 * u * f = X * (X * f) + X * f + X * f := by
  rw [two_mul_u, w_eq]
  ring

lemma coeff_mu_eq_zero (symm : ∀ i j, p i j = p j i) {k : ℕ} (hk : #s < k) :
    (mu p s).coeff k = 0 := by
  induction hn : #s using Nat.strong_induction_on generalizing s k with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [mu_empty, coeff_one, ite_eq_right (by simpa using hk.ne')]
    have h1 := card_erase_add_one hi
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h2 (m : ℕ) (hm : #(s.erase i) < m) : (mu p (s.erase i)).coeff m = 0 :=
      ih _ (by omega) hm rfl
    have h3 (m : ℕ) (hm : #(s.erase i) < m + 1) :
        (∑ j ∈ s.erase i, C (p i j) * mu p ((s.erase i).erase j)).coeff m = 0 := by
      rw [finsetSum_coeff]
      refine sum_eq_zero fun j hj ↦ ?_
      have h4 := card_erase_add_one hj
      rw [coeff_C_mul, ih _ (by omega) (by omega) rfl, mul_zero]
    rw [mu_eq symm hi, expand, w_mul, two_u_mul, coeff_sub, coeff_add, coeff_add, coeff_add,
      coeff_X_mul, coeff_X_mul, coeff_X_mul, h2 _ (by omega), h2 _ (by omega), h3 k (by omega)]
    obtain _ | k := k
    · simp
    · rw [coeff_X_mul, h3 k (by omega)]
      ring

lemma top_empty (p : I → I → ℝ) : top p ∅ = 1 := by simp [top, mu_empty]

/-- Any row can be removed. -/
lemma top_eq (symm : ∀ i j, p i j = p j i) {i : I} (hi : i ∈ s) :
    top p s = top p (s.erase i) - ∑ j ∈ s.erase i, p i j * top p ((s.erase i).erase j) := by
  have h1 := card_erase_add_one hi
  have h2 : (∑ j ∈ s.erase i, C (p i j) * mu p ((s.erase i).erase j)).coeff #(s.erase i) = 0 := by
    rw [finsetSum_coeff]
    refine sum_eq_zero fun j hj ↦ ?_
    have h4 := card_erase_add_one hj
    rw [coeff_C_mul, coeff_mu_eq_zero symm (by omega), mul_zero]
  rw [top, mu_eq symm hi, expand, w_mul, two_u_mul, ← h1, coeff_sub, coeff_add, coeff_add,
    coeff_add, coeff_X_mul, coeff_X_mul, coeff_X_mul, h2, coeff_mu_eq_zero symm (by omega), ← top,
    zero_add, add_zero, add_zero]
  congr 1
  rcases (s.erase i).eq_empty_or_nonempty with h3 | ⟨j, hj⟩
  · simp [h3]
  have h4 := card_erase_add_one hj
  rw [← h4, coeff_X_mul, finsetSum_coeff]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [coeff_C_mul, top, show #((s.erase i).erase j) = #((s.erase i).erase k) by
    rw [card_erase_of_mem hj, card_erase_of_mem hk]]

lemma top_congr {q : I → I → ℝ} (hp : ∀ i j, p i j = p j i) (hq : ∀ i j, q i j = q j i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j = q i j) : top p s = top q s := by
  rw [top, top, mu_congr hp hq h]

/-- A row without pairs can be left out. -/
lemma top_erase (symm : ∀ i j, p i j = p j i) {i : I} (hi : i ∈ s)
    (h : ∀ j ∈ s.erase i, p i j = 0) : top p s = top p (s.erase i) := by
  rw [top_eq symm hi, sum_eq_zero fun j hj ↦ by rw [h j hj, zero_mul], sub_zero]

/-- The numbers of the pairs that meet the set `S`. -/
def meet (p : I → I → ℝ) (S : Finset I) (i j : I) : ℝ := if i ∈ S ∨ j ∈ S then p i j else 0

lemma meet_symm (symm : ∀ i j, p i j = p j i) (S : Finset I) (i j : I) :
    meet p S i j = meet p S j i := by
  simp only [meet, or_comm (a := i ∈ S), symm i j]

/-- **The polynomial as a sum over sets of rows.** -/
theorem sum_top (symm : ∀ i j, p i j = p j i) (s : Finset I) :
    ∑ S ∈ s.powerset, X ^ #S * C (top (meet p S) s) = mu p s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [top_empty, mu_empty]
    have lt := card_erase_lt_of_mem hi
    -- Rows outside `t` do not matter for `top (meet p S) t`.
    have drop {t : Finset I} {k : I} (hk : k ∉ t) (S : Finset I) :
        top (meet p (insert k S)) t = top (meet p S) t :=
      top_congr (meet_symm symm _) (meet_symm symm _) fun x hx y hy _ ↦ by
        simp [meet, ne_of_mem_of_not_mem hx hk, ne_of_mem_of_not_mem hy hk]
    -- The sum over the sets of rows, with one row split off.
    have split {t : Finset I} {k : I} (hk : k ∈ t) (f : Finset I → ℝ[X]) :
        ∑ S ∈ t.powerset, f S = ∑ S ∈ (t.erase k).powerset, (f S + f (insert k S)) := by
      conv_lhs => rw [← insert_erase hk]
      rw [sum_powerset_insert (notMem_erase k t), sum_add_distrib]
    have pair (j : I) (hj : j ∈ s.erase i) : ∑ S ∈ s.powerset,
        X ^ #S * C (meet p S i j * top (meet p S) ((s.erase i).erase j)) =
          2 * u * (C (p i j) * mu p ((s.erase i).erase j)) := by
      rw [split hi, split hj, ← ih _ (card_erase_le.trans_lt lt) _ rfl, mul_sum, mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      have hjS : j ∉ S := fun h ↦ notMem_erase j _ (mem_powerset.mp hS h)
      have hiS : i ∉ S := fun h ↦ notMem_erase i s (mem_of_mem_erase (mem_powerset.mp hS h))
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have hit : i ∉ (s.erase i).erase j := fun h ↦ notMem_erase i s (mem_of_mem_erase h)
      rw [drop hit, drop hit, drop (notMem_erase j _), card_insert_of_notMem hiS,
        card_insert_of_notMem hjS, card_insert_of_notMem (by simp [hij, hiS]),
        card_insert_of_notMem hjS]
      simp only [meet, mem_insert, hiS, hjS, hij, hij.symm, or_false, or_true, ite_true,
        ite_false, zero_mul, C_0, mul_zero, C_mul]
      rw [two_mul_u, w_eq]
      ring
    have single : ∑ S ∈ s.powerset, X ^ #S * C (top (meet p S) (s.erase i)) =
        w * mu p (s.erase i) := by
      rw [split hi, ← ih _ lt _ rfl, mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      have hiS : i ∉ S := fun h ↦ notMem_erase i s (mem_powerset.mp hS h)
      rw [drop (notMem_erase i s), card_insert_of_notMem hiS, w_eq]
      ring
    rw [mu_eq symm hi, expand, ← single, mul_sum, ← sum_congr rfl pair, sum_comm,
      ← sum_sub_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [top_eq (meet_symm symm S) hi, C_sub, map_sum, mul_sub, mul_sum]

end ClearRows.Links
