module

public import ClearRows.Groups.Columns
public import ClearRows.Links.Heavy
public import ClearRows.Links.Top
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conflicts with at most two simple rows

If for each `k` at most two of the functions `p k j` are not zero, the mean of the product is a sum
over matchings, and the bound for simple rows applies.

* `top_anti`: the sums over matchings are antitone.
* `value_eq`: the mean as a sum over matchings.
* `le_value_of_two`: the bound.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset Links Polynomial

section Matchings

variable {I : Type*} [DecidableEq I] {a v : I → I → ℝ}

/-- The bound for simple rows. -/
lemma le_top {s : Finset I} (h : Links.System a v s) (hs : s.Nonempty) : 2 / 2 ^ #s ≤ top a s := by
  have h1 := bound _ _ _ s h (Nat.lt_succ_self _) #s
  rw [coeff_sub, ← top, sub_nonneg] at h1
  refine le_of_eq_of_le ?_ h1
  have hb : b ^ #s = C ((1 / 2) ^ #s) * X ^ #s := by rw [b, mul_pow, C_pow]
  have h2 : Links.a = (1 + X : ℝ[X]).comp (C (1 / 2) * X) := by simp [Links.a, b]
  rw [ring, ite_eq_right hs.card_pos.ne', coeff_add, h2, ← pow_comp, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, hb, coeff_C_mul, coeff_X_pow_self, Nat.choose_self]
  rw [one_div_pow]
  push_cast
  ring

lemma top_nonneg {s : Finset I} (h : Links.System a v s) : 0 ≤ top a s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [top_empty]
  · exact (by positivity : (0 : ℝ) ≤ 2 / 2 ^ #s).trans (le_top h hs)

/-- **Sums over matchings are antitone.** Only the larger numbers have to be a system. -/
theorem top_anti {q : I → I → ℝ} (hq : ∀ i j, q i j = q j i) {s : Finset I} (h : Links.System a v s)
    (le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i j ≤ a i j) : top a s ≤ top q s := by
  induction hn : #s using Nat.strong_induction_on generalizing s q with
  | _ n ih =>
    subst hn
    let r (t : Finset I) (i j : I) : ℝ := if i ∈ t ∨ j ∈ t then a i j else q i j
    have hr (t : Finset I) (i j : I) : r t i j = r t j i := by
      simp only [r, or_comm (a := i ∈ t), h.symm i j, hq i j]
    have r_le (t : Finset I) (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) (hij : i ≠ j) :
        r t i j ≤ a i j := by
      simp only [r]
      split_ifs
      exacts [le_rfl, le i hi j hj hij]
    have key (t : Finset I) (ht : t ⊆ s) : top (r t) s ≤ top q s := by
      induction t using Finset.induction_on with
      | empty => exact (congrArg (top · s) (by funext i j; simp [r])).le
      | insert i t hit IH =>
        refine le_trans ?_ (IH ((subset_insert _ _).trans ht))
        have hi := ht (mem_insert_self i t)
        have same {S : Finset I} (hS : i ∉ S) : top (r (insert i t)) S = top (r t) S :=
          top_congr (hr _) (hr _) fun x hx y hy _ ↦ by
            simp [r, ne_of_mem_of_not_mem hx hS, ne_of_mem_of_not_mem hy hS]
        rw [top_eq (hr _) hi, top_eq (hr _) hi, same (notMem_erase i s)]
        refine sub_le_sub_left (sum_le_sum fun j hj ↦ ?_) _
        have hjs := mem_of_mem_erase hj
        have sub : (s.erase i).erase j ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
        rw [same fun h ↦ notMem_erase i s (mem_of_mem_erase h)]
        refine mul_le_mul_of_nonneg_right ?_ ?_
        · have : r (insert i t) i j = a i j := by simp [r]
          rw [this]
          exact r_le t i hi j hjs (ne_of_mem_erase hj).symm
        · exact (top_nonneg (h.mono sub)).trans (ih _
            ((card_erase_lt_of_mem hj).trans (card_erase_lt_of_mem hi)) (hr t) (h.mono sub)
              (fun x hx y hy ↦ r_le t x (sub hx) y (sub hy)) rfl)
    refine le_trans (top_congr h.symm (hr s) fun i hi j _ _ ↦ ?_).le (key s subset_rfl)
    simp [r, hi]

end Matchings

variable {J K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq J]
  {Q : K → V → ℝ} {p : K → J → V → ℝ}

/-- **The mean as a sum over matchings.** -/
theorem value_eq (Q1 : ∀ k, ∑ v, Q k v = 1) (h0 : ∀ j, rest Q p j ≠ 0)
    (two : ∀ k i j l, i ≠ j → i ≠ l → j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0) (s : Finset J) :
    value Q p s = (∏ j ∈ s, rest Q p j) *
      top (fun i j ↦ -(∑ k, cov Q p k i j) / (rest Q p i * rest Q p j)) s := by
  have symm (i j : J) : -(∑ k, cov Q p k i j) / (rest Q p i * rest Q p j) =
      -(∑ k, cov Q p k j i) / (rest Q p j * rest Q p i) := by
    simp only [cov, mul_comm (p _ i _), mul_comm (avg Q p _ i), mul_comm (rest Q p i)]
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [value_empty Q1, top_empty]
    have lt := card_erase_lt_of_mem hi
    have h1 := mean_prod_insert (p := p) Q1 (notMem_erase i s) fun k j hj l hl hjl ↦
      two k i j l (ne_of_mem_erase hj).symm (ne_of_mem_erase hl).symm hjl
    rw [insert_erase hi] at h1
    rw [h1, top_eq symm hi, ih _ lt _ rfl, ← mul_prod_erase s _ hi, mul_sub, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib, mul_assoc]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [ih _ ((card_erase_le (a := j)).trans_lt lt) _ rfl,
      ← mul_prod_erase _ _ hj]
    have hi0 := h0 i
    have hj0 := h0 j
    field_simp

/-- **The bound,** if for each `k` at most two of the functions `p k j` are not zero. -/
theorem Columns.le_value_of_two [Fintype J] [Nonempty J] {w : K → J → ℝ} (h : Columns Q p w)
    (two : ∀ k i j l, i ≠ j → i ≠ l → j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0) :
    2 / 4 ^ Fintype.card J ≤ value Q p univ := by
  classical
  have w0 := h.weight_nonneg
  -- The weight of the labels of row `i` that have conflicts with an arbitrary row `k`, for
  -- the `k` that have conflicts with both `i` and `j`.
  let W (i j : J) : ℝ := ∑ k, if p k i = 0 ∨ p k j = 0 then 0 else w k i
  let a (i j : J) : ℝ := min (W i j * W j i) (min (W i j / 2) (W j i / 2))
  have W0 (i j : J) : 0 ≤ W i j := sum_nonneg fun k _ ↦ by split_ifs; exacts [le_rfl, w0 k i]
  have sys : Links.System a W univ := by
    refine ⟨fun i j ↦ ?_, fun i _ j _ _ ↦ ?_, fun i _ j _ _ ↦ W0 i j,
      fun i _ j _ _ ↦ min_le_left _ _,
      fun i _ j _ _ ↦ (min_le_right _ _).trans (min_le_left _ _), fun i _ ↦ ?_⟩
    · simp only [a, mul_comm (W i j), min_comm (W i j / 2)]
    · have h1 := W0 i j
      have h2 := W0 j i
      exact le_min (mul_nonneg h1 h2) (le_min (by linarith) (by linarith))
    · refine le_trans ?_ (h.sum_weight i)
      rw [sum_comm]
      refine sum_le_sum fun k _ ↦ ?_
      by_cases hk : ∃ j ∈ univ.erase i, ¬ (p k i = 0 ∨ p k j = 0)
      · obtain ⟨j, hj, hkj⟩ := hk
        rw [sum_eq_single_of_mem j hj fun l hl hlj ↦ ite_eq_left ?_, ite_eq_right hkj]
        rcases two k i j l (ne_of_mem_erase hj).symm (ne_of_mem_erase hl).symm hlj.symm with
          h | h | h
        exacts [.inl h, absurd (.inr h) hkj, .inr h]
      · push Not at hk
        rw [sum_eq_zero fun j hj ↦ ite_eq_left ?_]
        · exact w0 k i
        · by_contra h
          exact hk j hj |>.elim (fun h' ↦ h (.inl h')) fun h' ↦ h (.inr h')
  have cov_le (i j : J) : -(4 * ∑ k, cov Q p k i j) ≤ a i j := by
    let x (i j : J) (k : K) : ℝ := if p k i = 0 ∨ p k j = 0 then 0 else min (w k i) (1 / 2)
    have x0 (i j : J) (k : K) : 0 ≤ x i j k := by
      simp only [x]
      split_ifs
      exacts [le_rfl, le_min (w0 k i) (by norm_num)]
    have x1 (i j : J) (k : K) : x i j k ≤ 1 / 2 := by
      simp only [x]
      split_ifs
      exacts [by norm_num, min_le_right _ _]
    have xW (i j : J) : ∑ k, x i j k ≤ W i j := sum_le_sum fun k _ ↦ by
      simp only [x]
      split_ifs
      exacts [le_rfl, min_le_left _ _]
    have h1 : -(4 * ∑ k, cov Q p k i j) ≤ ∑ k, x i j k * x j i k := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      by_cases hk : p k i = 0 ∨ p k j = 0
      · have : cov Q p k i j = 0 := by rcases hk with h | h <;> simp [cov, avg, h]
        rw [this]
        simpa using mul_nonneg (x0 i j k) (x0 j i k)
      · simp only [x, ite_eq_right hk, ite_eq_right (or_comm.not.mp hk)]
        exact h.neg_cov_le k i j
    refine h1.trans (le_min ?_ (le_min ?_ ?_))
    · refine le_trans ?_ (mul_le_mul (xW i j) (xW j i) (sum_nonneg fun k _ ↦ x0 j i k) (W0 i j))
      rw [sum_mul]
      exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (single_le_sum (fun k _ ↦ x0 j i k) (mem_univ k)) (x0 i j k)
    · refine le_trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (x1 j i k) (x0 i j k)) ?_
      rw [← sum_mul]
      linarith [xW i j]
    · refine le_trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (x1 i j k) (x0 j i k)) ?_
      rw [← mul_sum]
      linarith [xW j i]
  have r1 := h.half_le_rest
  have r0 (j : J) : 0 < rest Q p j := by linarith [r1 j]
  rw [value_eq h.sum_prob (fun j ↦ (r0 j).ne') two]
  have h1 := le_top sys univ_nonempty
  have h2 := top_anti (q := fun i j ↦ -(∑ k, cov Q p k i j) / (rest Q p i * rest Q p j))
    (fun i j ↦ by
      simp only [cov, mul_comm (p _ i _), mul_comm (avg Q p _ i), mul_comm (rest Q p i)]) sys
    fun i hi j hj hij ↦ by
      rw [div_le_iff₀ (mul_pos (r0 i) (r0 j))]
      have h3 := mul_le_mul (r1 i) (r1 j) (by norm_num) (r0 i).le
      have h4 := mul_le_mul_of_nonneg_left h3 (sys.nonneg i hi j hj hij)
      linarith [cov_le i j]
  have h3 : (1 / 2 : ℝ) ^ Fintype.card J ≤ ∏ j, rest Q p j := by
    rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ r1 j
  rw [card_univ] at h1
  refine le_trans (le_of_eq ?_) (mul_le_mul h3 (h1.trans h2) (by positivity)
    (prod_nonneg fun j _ ↦ (r0 j).le))
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_div_pow]
  field_simp

end ClearRows.Groups
