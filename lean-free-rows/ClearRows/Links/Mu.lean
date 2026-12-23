module

public import ClearRows.Links.Order

/-!
# The polynomial of a system of pairs

For a symmetric function `p` on pairs and a finite set `s` of rows, `mu p s` is the sum over all
matchings `M` in `s` of `w ^ (#s - 2 * #M)` times the product of `-(w ^ 2 - 1) * p i j` over `M`. It
is defined by a recursion that removes one row, and `mu_eq` shows that any row can be removed.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I]

/-- The matching polynomial, by removing one row. -/
noncomputable def mu (p : I → I → ℝ) (s : Finset I) : ℝ[X] :=
  if h : s.Nonempty then
    w * mu p (s.erase h.choose) - 2 * u * ∑ j : {j // j ∈ s.erase h.choose},
      C (p h.choose j) * mu p ((s.erase h.choose).erase j)
  else 1
termination_by #s
decreasing_by
  · exact card_erase_lt_of_mem h.choose_spec
  · exact (card_erase_le).trans_lt (card_erase_lt_of_mem h.choose_spec)

variable {p : I → I → ℝ}

lemma mu_empty (p : I → I → ℝ) : mu p ∅ = 1 := by
  rw [mu]
  simp

/-- The expression with one row removed. -/
noncomputable def expand (p : I → I → ℝ) (s : Finset I) (i : I) : ℝ[X] :=
  w * mu p (s.erase i) - 2 * u * ∑ j ∈ s.erase i, C (p i j) * mu p ((s.erase i).erase j)

lemma exists_mu_eq (p : I → I → ℝ) {s : Finset I} (h : s.Nonempty) :
    ∃ i ∈ s, mu p s = expand p s i := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  rw [mu, dite_eq_left h, expand,
    ← sum_coe_sort (s.erase h.choose) fun j ↦ C (p h.choose j) * mu p ((s.erase h.choose).erase j)]

/-- The expression with two rows removed. The set `t` has the other rows. -/
noncomputable def expandTwo (p : I → I → ℝ) (t : Finset I) (i j : I) : ℝ[X] :=
  (w ^ 2 - 2 * u * C (p i j)) * mu p t - 2 * u * w * ∑ k ∈ t, C (p i k) * mu p (t.erase k) -
    2 * u * w * ∑ l ∈ t, C (p j l) * mu p (t.erase l) +
      4 * u ^ 2 * ∑ k ∈ t, ∑ l ∈ t.erase k, C (p i k) * C (p j l) * mu p ((t.erase k).erase l)

lemma expandTwo_comm (symm : ∀ i j, p i j = p j i) (t : Finset I) (i j : I) :
    expandTwo p t i j = expandTwo p t j i := by
  have h : ∑ k ∈ t, ∑ l ∈ t.erase k, C (p i k) * C (p j l) * mu p ((t.erase k).erase l) =
      ∑ k ∈ t, ∑ l ∈ t.erase k, C (p j k) * C (p i l) * mu p ((t.erase k).erase l) := by
    rw [sum_comm' (t' := t) (s' := fun l ↦ t.erase l) fun k l ↦ by
      simp only [mem_erase]; tauto]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [erase_right_comm, mul_comm (C (p i l))]
  rw [expandTwo, expandTwo, h, symm i j]
  ring

/-- Remove `i`, then `j` from every remaining set. -/
lemma expand_eq_expandTwo {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j)
    (ih : ∀ t, #t < #s → ∀ i ∈ t, mu p t = expand p t i) :
    expand p s i = expandTwo p ((s.erase i).erase j) i j := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨h.symm, hj⟩
  have lt := card_erase_lt_of_mem hi
  rw [expand, ih _ lt j hj', ← add_sum_erase _ _ hj', expandTwo]
  have e : ∑ k ∈ (s.erase i).erase j, C (p i k) * mu p ((s.erase i).erase k) =
      w * ∑ k ∈ (s.erase i).erase j, C (p i k) * mu p (((s.erase i).erase j).erase k) -
        2 * u * ∑ k ∈ (s.erase i).erase j, ∑ l ∈ ((s.erase i).erase j).erase k,
          C (p i k) * C (p j l) * mu p ((((s.erase i).erase j).erase k).erase l) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [ih _ (card_erase_le.trans_lt lt) j (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, hj'⟩), expand,
      erase_right_comm (a := k)]
    simp only [mul_assoc (C (p i k)), ← mul_sum]
    ring
  rw [e, expand]
  ring

/-- **Any row can be removed.** -/
theorem mu_eq (symm : ∀ i j, p i j = p j i) {s : Finset I} {i : I} (hi : i ∈ s) :
    mu p s = expand p s i := by
  induction h : #s using Nat.strong_induction_on generalizing s i with
  | _ n ih =>
    subst h
    have ih' (t : Finset I) (ht : #t < #s) (i : I) (hi : i ∈ t) : mu p t = expand p t i :=
      ih _ ht hi rfl
    obtain ⟨j, hj, e⟩ := exists_mu_eq p ⟨i, hi⟩
    rcases eq_or_ne j i with rfl | hij
    · exact e
    · rw [e, expand_eq_expandTwo hj hi hij ih', expandTwo_comm symm, erase_right_comm,
        ← expand_eq_expandTwo hi hj hij.symm ih']

/-- Two rows can be removed. -/
lemma mu_eq_expandTwo (symm : ∀ i j, p i j = p j i) {s : Finset I} {i j : I} (hi : i ∈ s)
    (hj : j ∈ s) (h : i ≠ j) : mu p s = expandTwo p ((s.erase i).erase j) i j := by
  rw [mu_eq symm hi, expand_eq_expandTwo hi hj h fun t _ i hi ↦ mu_eq symm hi]

/-- Only the pairs of rows in `s` matter. -/
lemma mu_congr {q : I → I → ℝ} (hp : ∀ i j, p i j = p j i) (hq : ∀ i j, q i j = q j i)
    {s : Finset I} (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j = q i j) : mu p s = mu q s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [mu_empty, mu_empty]
    have lt := card_erase_lt_of_mem hi
    have sub (j : I) (hj : j ∈ s.erase i) : j ∈ s := mem_of_mem_erase hj
    have e {t : Finset I} (ht : t ⊆ s.erase i) : mu p t = mu q t :=
      ih _ ((card_le_card ht).trans_lt lt) (fun j hj k hk ↦ h j (sub j (ht hj)) k (sub k (ht hk)))
        rfl
    rw [mu_eq hp hi, mu_eq hq hi, expand, expand, e subset_rfl]
    congr 2
    refine sum_congr rfl fun j hj ↦ ?_
    rw [e (erase_subset _ _), h i hi j (sub j hj) (ne_of_mem_erase hj).symm]

end ClearRows.Links
