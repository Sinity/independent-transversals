module

public import ClearRows.Links.Heavy
public import ClearRows.Systems.Weights
import ClearRows.Links.Main
import Mathlib.Tactic.Linarith

/-!
# Simple rows

If the labels of every row have conflicts with one other row only, then the numbers `share G P i j`
satisfy the condition for the pairs of rows.

* `system`: this condition.
* `choose_le`, `two_div_le`: the coefficients of the bound.
-/

@[expose] public section

namespace ClearRows.Links

open Finset

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P : I → V → ℝ}

/-- The probabilities of conflicts and the weights are a system. -/
lemma system (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1) (one : SimpleRows G P univ)
    (half : Half G P) : System (link G P) (share G P) univ := by
  refine ⟨link_symm, fun i _ j _ _ ↦ link_nonneg h0 i j, fun i _ j _ _ ↦ share_nonneg h0 i j,
    fun i _ j _ _ ↦ link_le_mul h0 i j, fun i _ j _ hij ↦ ?_,
    fun i hi ↦ (sum_share_le h0 one hi).trans_eq (h1 i)⟩
  linarith [link_le_share (G := G) h0 fun u hu ↦ half.rowLoad_le h0 hij hu]

/-- The mean of the binomial coefficients of the number of clear rows. -/
theorem choose_le (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1) (one : SimpleRows G P univ)
    (half : Half G P) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  choose_le_of_system h0 h1 (system h0 h1 one half) hm

/-- The probability of no conflict. -/
theorem two_div_le [Nonempty I] (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (one : SimpleRows G P univ) (half : Half G P) : 2 / 2 ^ Fintype.card I ≤
      ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  have h := coeff_ring_le h0 h1 (system h0 h1 one half) (Fintype.card I)
  rw [coeff_ring Fintype.card_ne_zero, ite_eq_left rfl, Nat.choose_self, Nat.cast_one,
    ← add_div, one_add_one_eq_two] at h
  refine h.trans_eq ?_
  rw [mean, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [clearRows, filter_true_of_mem fun i _ ↦ hx i, card_univ, Nat.choose_self, Nat.cast_one,
      mul_one, prob]
  · rw [Nat.choose_eq_zero_of_lt, Nat.cast_zero, mul_zero]
    push Not at hx
    obtain ⟨i, j, hij⟩ := hx
    rw [← card_univ, clearRows]
    exact card_lt_card (filter_ssubset.mpr ⟨i, mem_univ i, fun h ↦ h j hij⟩)

end ClearRows.Links
