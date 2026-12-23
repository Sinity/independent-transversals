module

public import ClearRows.Systems.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums over matchings with smaller numbers

`val d l s` is the sum over all matchings in `s` of the product of `-l i j` over the pairs and of
`2 - d i` over the other rows. If `D` and `L` satisfy the conditions `System`, smaller numbers `d`
and `l`, possibly negative, give a larger sum, with an explicit gain for `d`.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset

variable {I : Type*} [DecidableEq I] {D d : I → ℝ} {W L l : I → I → ℝ}

/-- **Smaller numbers.** -/
theorem val_add_le {s : Finset I} (h : System D W L s) (hl : ∀ i j, l i j = l j i)
    (hd : ∀ i ∈ s, d i ≤ D i) (le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ L i j) :
    val D L s + ∑ i ∈ s, (D i - d i) * val D L (s.erase i) ≤ val d l s := by
  induction hn : #s using Nat.strong_induction_on generalizing s d l with
  | _ n ih =>
    subst hn
    -- The numbers of the rows in `t` are replaced by the larger ones.
    let e (t : Finset I) (i : I) : ℝ := if i ∈ t then D i else d i
    let r (t : Finset I) (i j : I) : ℝ := if i ∈ t ∨ j ∈ t then L i j else l i j
    have hr (t : Finset I) (i j : I) : r t i j = r t j i := by
      simp only [r, or_comm (a := i ∈ t), h.symm i j, hl i j]
    have he (t : Finset I) (i : I) (hi : i ∈ s) : e t i ≤ D i := by
      simp only [e]
      split_ifs
      exacts [le_rfl, hd i hi]
    have hrL (t : Finset I) (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) (hij : i ≠ j) :
        r t i j ≤ L i j := by
      simp only [r]
      split_ifs
      exacts [le_rfl, le i hi j hj hij]
    have smaller (t S : Finset I) (hS : S ⊆ s) (hc : #S < #s) :
        val D L S ≤ val (e t) (r t) S := by
      have hS' := h.mono hS
      refine le_trans (le_add_of_nonneg_right (sum_nonneg fun i hi ↦ mul_nonneg
        (sub_nonneg.mpr (he t i (hS hi))) (hS'.mono (erase_subset i S)).val_nonneg))
        (ih _ hc hS' (hr t) (fun i hi ↦ he t i (hS hi))
          (fun i hi j hj ↦ hrL t i (hS hi) j (hS hj)) rfl)
    have key (t : Finset I) (ht : t ⊆ s) : val (e t) (r t) s +
        ∑ i ∈ t, (D i - d i) * val D L (s.erase i) ≤ val d l s := by
      induction t using Finset.induction_on with
      | empty =>
        have h1 : e ∅ = d := funext fun i ↦ by simp [e]
        have h2 : r ∅ = l := funext fun i ↦ funext fun j ↦ by simp [r]
        simp [h1, h2]
      | insert i t hit iht =>
        have hi := ht (mem_insert_self i t)
        refine le_trans ?_ (iht ((subset_insert _ _).trans ht))
        have same {S : Finset I} (hS : i ∉ S) :
            val (e (insert i t)) (r (insert i t)) S = val (e t) (r t) S :=
          val_congr (hr _) (hr _) (fun x hx ↦ by simp [e, ne_of_mem_of_not_mem hx hS])
            fun x hx y hy _ ↦ by
              simp [r, ne_of_mem_of_not_mem hx hS, ne_of_mem_of_not_mem hy hS]
        have h1 := smaller t _ (erase_subset i s) (card_erase_lt_of_mem hi)
        have h2 : ∑ j ∈ s.erase i, r t i j * val (e t) (r t) ((s.erase i).erase j) ≤
            ∑ j ∈ s.erase i, r (insert i t) i j * val (e t) (r t) ((s.erase i).erase j) := by
          refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ ?_
          · have e1 : r (insert i t) i j = L i j := by simp [r]
            rw [e1]
            exact hrL t i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
          · have sub := (erase_subset j _).trans (erase_subset i s)
            exact (h.mono sub).val_nonneg.trans
              (smaller t _ sub (card_erase_le.trans_lt (card_erase_lt_of_mem hi)))
        have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hd i hi))
        have e2 : e (insert i t) i = D i := by simp [e]
        have e3 : e t i = d i := by simp [e, hit]
        rw [sum_insert hit, val_eq (hr _) hi, val_eq (hr t) hi, expand, expand,
          same (notMem_erase i s), e2, e3, sum_congr rfl fun j _ ↦ by
            rw [same fun h ↦ notMem_erase i s (mem_of_mem_erase h)]]
        linarith
    have h1 := key s subset_rfl
    rwa [val_congr (d' := D) (hr s) h.symm (fun i hi ↦ by simp [e, hi]) fun i hi j _ _ ↦ by
      simp [r, hi]] at h1

end ClearRows.Groups
