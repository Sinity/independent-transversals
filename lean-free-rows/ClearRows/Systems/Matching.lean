module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums over matchings

For a finite set `s` of rows, `val d l s` is the sum over all matchings in `s` of the product of
`-l i j` over the pairs of the matching and of `2 - d i` over the other rows. It is defined by a
recursion that removes one row, and `val_eq` shows that any row can be removed.

* `System`: the conditions for the numbers `d` and `l`, with weights `W`.
* `System.val_nonneg`: the value is nonnegative.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I : Type*} [DecidableEq I]

/-- The sum over the matchings, by removing one row. -/
noncomputable def val (d : I → ℝ) (l : I → I → ℝ) (s : Finset I) : ℝ :=
  if h : s.Nonempty then
    (2 - d h.choose) * val d l (s.erase h.choose) - ∑ j : {j // j ∈ s.erase h.choose},
      l h.choose j * val d l ((s.erase h.choose).erase j)
  else 1
termination_by #s
decreasing_by
  · exact card_erase_lt_of_mem h.choose_spec
  · exact (card_erase_le).trans_lt (card_erase_lt_of_mem h.choose_spec)

variable {d : I → ℝ} {l : I → I → ℝ}

lemma val_empty (d : I → ℝ) (l : I → I → ℝ) : val d l ∅ = 1 := by
  rw [val]
  simp

/-- The expression with one row removed. -/
noncomputable def expand (d : I → ℝ) (l : I → I → ℝ) (s : Finset I) (i : I) : ℝ :=
  (2 - d i) * val d l (s.erase i) - ∑ j ∈ s.erase i, l i j * val d l ((s.erase i).erase j)

lemma exists_val_eq (d : I → ℝ) (l : I → I → ℝ) {s : Finset I} (h : s.Nonempty) :
    ∃ i ∈ s, val d l s = expand d l s i := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  rw [val, dite_eq_left h, expand,
    ← sum_coe_sort (s.erase h.choose) fun j ↦ l h.choose j * val d l ((s.erase h.choose).erase j)]

/-- The expression with two rows removed. The set `t` has the other rows. -/
noncomputable def expandTwo (d : I → ℝ) (l : I → I → ℝ) (t : Finset I) (i j : I) : ℝ :=
  ((2 - d i) * (2 - d j) - l i j) * val d l t - (2 - d j) * ∑ k ∈ t, l i k * val d l (t.erase k) -
    (2 - d i) * ∑ k ∈ t, l j k * val d l (t.erase k) +
      ∑ k ∈ t, ∑ m ∈ t.erase k, l i k * l j m * val d l ((t.erase k).erase m)

lemma expandTwo_comm (symm : ∀ i j, l i j = l j i) (t : Finset I) (i j : I) :
    expandTwo d l t i j = expandTwo d l t j i := by
  have h : ∑ k ∈ t, ∑ m ∈ t.erase k, l i k * l j m * val d l ((t.erase k).erase m) =
      ∑ k ∈ t, ∑ m ∈ t.erase k, l j k * l i m * val d l ((t.erase k).erase m) := by
    rw [sum_comm' (t' := t) (s' := fun m ↦ t.erase m) fun k m ↦ by
      simp only [mem_erase]; tauto]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [erase_right_comm, mul_comm (l i m)]
  rw [expandTwo, expandTwo, h, symm i j]
  ring

/-- Remove `i`, then `j` from every remaining set. -/
lemma expand_eq_expandTwo {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j)
    (ih : ∀ t, #t < #s → ∀ i ∈ t, val d l t = expand d l t i) :
    expand d l s i = expandTwo d l ((s.erase i).erase j) i j := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨h.symm, hj⟩
  have lt := card_erase_lt_of_mem hi
  rw [expand, ih _ lt j hj', ← add_sum_erase _ _ hj', expandTwo]
  have e : ∑ k ∈ (s.erase i).erase j, l i k * val d l ((s.erase i).erase k) =
      (2 - d j) * ∑ k ∈ (s.erase i).erase j, l i k * val d l (((s.erase i).erase j).erase k) -
        ∑ k ∈ (s.erase i).erase j, ∑ m ∈ ((s.erase i).erase j).erase k,
          l i k * l j m * val d l ((((s.erase i).erase j).erase k).erase m) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [ih _ (card_erase_le.trans_lt lt) j (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, hj'⟩), expand,
      erase_right_comm (a := k)]
    simp only [mul_assoc (l i k), ← mul_sum]
    ring
  rw [e, expand]
  ring

/-- **Any row can be removed.** -/
theorem val_eq (symm : ∀ i j, l i j = l j i) {s : Finset I} {i : I} (hi : i ∈ s) :
    val d l s = expand d l s i := by
  induction h : #s using Nat.strong_induction_on generalizing s i with
  | _ n ih =>
    subst h
    have ih' (t : Finset I) (ht : #t < #s) (i : I) (hi : i ∈ t) : val d l t = expand d l t i :=
      ih _ ht hi rfl
    obtain ⟨j, hj, e⟩ := exists_val_eq d l ⟨i, hi⟩
    rcases eq_or_ne j i with rfl | hij
    · exact e
    · rw [e, expand_eq_expandTwo hj hi hij ih', expandTwo_comm symm, erase_right_comm,
        ← expand_eq_expandTwo hi hj hij.symm ih']

/-- Only the rows in `s` matter. -/
lemma val_congr {d' : I → ℝ} {l' : I → I → ℝ} (hl : ∀ i j, l i j = l j i)
    (hl' : ∀ i j, l' i j = l' j i) {s : Finset I} (hd : ∀ i ∈ s, d i = d' i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j = l' i j) : val d l s = val d' l' s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [val_empty, val_empty]
    have lt := card_erase_lt_of_mem hi
    have sub (j : I) (hj : j ∈ s.erase i) : j ∈ s := mem_of_mem_erase hj
    have e {t : Finset I} (ht : t ⊆ s.erase i) : val d l t = val d' l' t :=
      ih _ ((card_le_card ht).trans_lt lt) (fun j hj ↦ hd j (sub j (ht hj)))
        (fun j hj k hk ↦ h j (sub j (ht hj)) k (sub k (ht hk))) rfl
    rw [val_eq hl hi, val_eq hl' hi, expand, expand, e subset_rfl, hd i hi]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [e (erase_subset _ _), h i hi j (sub j hj) (ne_of_mem_erase hj).symm]

/-- The function `d` with `a` added at `j`. -/
def raise (d : I → ℝ) (j : I) (a : ℝ) (i : I) : ℝ := d i + if i = j then a else 0

lemma val_raise_of_notMem (hl : ∀ i j, l i j = l j i) {s : Finset I} {j : I} (hj : j ∉ s) (a : ℝ) :
    val (raise d j a) l s = val d l s :=
  val_congr hl hl (fun i hi ↦ by simp [raise, ne_of_mem_of_not_mem hi hj]) fun _ _ _ _ _ ↦ rfl

lemma val_raise (hl : ∀ i j, l i j = l j i) {s : Finset I} {j : I} (hj : j ∈ s) (a : ℝ) :
    val (raise d j a) l s = val d l s - a * val d l (s.erase j) := by
  rw [val_eq hl hj, val_eq (d := d) hl hj, expand, expand,
    val_raise_of_notMem hl (notMem_erase j s), sum_congr rfl fun k _ ↦ by
      rw [val_raise_of_notMem hl fun h ↦ notMem_erase j s (mem_of_mem_erase h)]]
  simp only [raise, ite_true]
  ring

/-- The numbers `l i j` are bounded by weights, and the weights of a row have a bounded sum. -/
structure System (d : I → ℝ) (W l : I → I → ℝ) (s : Finset I) : Prop where
  symm : ∀ i j, l i j = l j i
  d_nonneg : ∀ i ∈ s, 0 ≤ d i
  weight_nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ W i j
  nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ l i j
  le_mul : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ W i j * W j i
  le_weight : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ W i j
  sum_le : ∀ i ∈ s, d i + ∑ j ∈ s.erase i, W i j ≤ 2

variable {W : I → I → ℝ} {s t : Finset I}

lemma System.mono (h : System d W l s) (hts : t ⊆ s) : System d W l t where
  symm := h.symm
  d_nonneg i hi := h.d_nonneg i (hts hi)
  weight_nonneg i hi j hj := h.weight_nonneg i (hts hi) j (hts hj)
  nonneg i hi j hj := h.nonneg i (hts hi) j (hts hj)
  le_mul i hi j hj := h.le_mul i (hts hi) j (hts hj)
  le_weight i hi j hj := h.le_weight i (hts hi) j (hts hj)
  sum_le i hi := (add_le_add_right (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hts)
    fun j hj _ ↦ h.weight_nonneg i (hts hi) j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
      _).trans (h.sum_le i (hts hi))

/-- **The value is nonnegative.** -/
theorem System.val_nonneg (h : System d W l s) : 0 ≤ val d l s := by
  induction hn : #s using Nat.strong_induction_on generalizing s d with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [val_empty]
      exact zero_le_one
    have lt := card_erase_lt_of_mem hi
    have h0 := ih _ lt (h.mono (erase_subset i s)) rfl
    have h1 (j : I) (hj : j ∈ s.erase i) : l i j * val d l ((s.erase i).erase j) ≤
        W i j * val d l (s.erase i) := by
      have hj' := mem_of_mem_erase hj
      have hij := (ne_of_mem_erase hj).symm
      have h2 : 0 ≤ val (raise d j (W j i)) l (s.erase i) := by
        refine ih _ lt (d := raise d j (W j i)) ?_ rfl
        have h3 := h.mono (erase_subset i s)
        refine ⟨h.symm, fun k hk ↦ ?_, h3.weight_nonneg, h3.nonneg, h3.le_mul, h3.le_weight,
          fun k hk ↦ ?_⟩
        · unfold raise
          split_ifs with e
          · exact add_nonneg (h3.d_nonneg k hk) (h.weight_nonneg j hj' i hi hij.symm)
          · simpa using h3.d_nonneg k hk
        · unfold raise
          split_ifs with e
          · subst e
            have h4 := h.sum_le k hj'
            rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hij, hi⟩), erase_right_comm] at h4
            linarith
          · simpa using h3.sum_le k hk
      rw [val_raise h.symm hj] at h2
      have h3 := ih _ (card_erase_le.trans_lt lt)
        (h.mono ((erase_subset j _).trans (erase_subset i s))) rfl
      have h4 := mul_le_mul_of_nonneg_right (h.le_mul i hi j hj' hij) h3
      have h5 := mul_nonneg (h.weight_nonneg i hi j hj' hij) h2
      linarith
    have h2 := sum_le_sum h1
    rw [← sum_mul] at h2
    have h3 := mul_nonneg (sub_nonneg.mpr (h.sum_le i hi)) h0
    rw [val_eq h.symm hi, expand]
    linarith

/-- Larger numbers `l` in one row give a smaller value. -/
lemma val_le_val_row {l' : I → I → ℝ} (h : System d W l s) (hl' : ∀ i j, l' i j = l' j i) {i : I}
    (hi : i ∈ s) (same : ∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k → l j k = l' j k)
    (le : ∑ j ∈ s.erase i, l i j * val d l ((s.erase i).erase j) ≤
      ∑ j ∈ s.erase i, l' i j * val d l ((s.erase i).erase j)) : val d l' s ≤ val d l s := by
  have e (t : Finset I) (ht : t ⊆ s.erase i) : val d l' t = val d l t :=
    val_congr hl' h.symm (fun _ _ ↦ rfl) fun j hj k hk hjk ↦ (same j (ht hj) k (ht hk) hjk).symm
  rw [val_eq h.symm hi, val_eq hl' hi, expand, expand, e _ subset_rfl,
    sum_congr rfl fun j _ ↦ by rw [e _ (erase_subset j _)]]
  linarith

/-- Larger numbers `l` give a smaller value. -/
lemma val_le_val {l' : I → I → ℝ} (h : System d W l s) (h' : System d W l' s)
    (le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ l' i j) : val d l' s ≤ val d l s := by
  let r (t : Finset I) (i j : I) : ℝ := if i ∈ t ∨ j ∈ t then l' i j else l i j
  have hr (t : Finset I) : System d W (r t) s := by
    refine ⟨fun i j ↦ ?_, h.d_nonneg, h.weight_nonneg, fun i hi j hj hij ↦ ?_,
      fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_, h.sum_le⟩
    · simp only [r, or_comm (a := i ∈ t), h.symm i j, h'.symm i j]
    all_goals
      simp only [r]
      split_ifs
    exacts [h'.nonneg i hi j hj hij, h.nonneg i hi j hj hij, h'.le_mul i hi j hj hij,
      h.le_mul i hi j hj hij, h'.le_weight i hi j hj hij, h.le_weight i hi j hj hij]
  have key (t : Finset I) : val d (r t) s ≤ val d l s := by
    induction t using Finset.induction_on with
    | empty =>
      have : r ∅ = l := by
        funext i j
        simp [r]
      rw [this]
    | insert i t _ iht =>
      refine le_trans ?_ iht
      by_cases hi : i ∈ s
      · refine val_le_val_row (hr t) (hr _).symm hi (fun j hj k hk _ ↦ ?_)
          (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ ?_)
        · simp [r, ne_of_mem_erase hj, ne_of_mem_erase hk]
        · have := le i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
          simp only [r, mem_insert_self, true_or, ite_true]
          split_ifs
          exacts [le_rfl, this]
        · exact ((hr t).mono ((erase_subset j _).trans (erase_subset i s))).val_nonneg
      · refine (val_congr (hr _).symm (hr t).symm (fun _ _ ↦ rfl) fun j hj k hk _ ↦ ?_).le
        simp [r, ne_of_mem_of_not_mem hj hi, ne_of_mem_of_not_mem hk hi]
  rw [val_congr h'.symm (hr s).symm (fun _ _ ↦ rfl) fun i hi j _ _ ↦ by simp [r, hi]]
  exact key s

end ClearRows
