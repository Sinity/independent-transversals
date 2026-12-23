module

public import ClearRows.Blocked.Draw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One arbitrary row

The row `o` is arbitrary, and in all other rows each label has conflicts with one other row only.

* `label_le`: the bound for each label of row `o`, if there are at least four rows.
* `two_div_le_of_one_arbitrary`: the probability of no conflict.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P : I → V → ℝ} {o : I}

variable (h0 : ∀ i v, 0 ≤ P i v) (h1 : ∀ i, ∑ v, P i v = 1) (one : SimpleRows G P (univ.erase o))
  (half : Half G P)

include h0 h1 one half

/-- The bound for the other rows, if the label `u` of row `o` is fixed. -/
lemma le_mean_near {n : ℕ} (hn : Fintype.card I = n + 1) (n0 : n ≠ 0) (n2 : n ≠ 2) (u : V) :
    (2 - 2 * ∑ j ∈ univ.erase o, rowLoad G P j u) / 2 ^ n ≤
      mean P (ok G (fun _ ↦ near G u) (univ.erase o)) := by
  have hc : #(univ.erase o) = n := by
    rw [card_erase_of_mem (mem_univ o), card_univ, hn, Nat.add_sub_cancel]
  have h := field_le (B := fun _ ↦ near G u) h0 h1 one half (hc ▸ n0) (hc ▸ n2)
  simp only [sum_near, hc] at h
  exact (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans h

/-- **The bound for each label of row `o`.** -/
theorem label_le (four : 4 ≤ Fintype.card I) (u : V) :
    P o u * ((2 - 2 * ∑ j ∈ univ.erase o, rowLoad G P j u) / 2 ^ (Fintype.card I - 1)) ≤
      ∑ x : I → V with x o = u ∧ ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  refine (mul_le_mul_of_nonneg_left (le_mean_near h0 h1 one half (by omega) (by omega) (by omega) u)
    (h0 o u)).trans_eq ?_
  have h := mean_draw (G := G) (B := fun _ ↦ ∅) h1 (mem_univ o) fun v ↦ if v = u then 1 else 0
  simp only [notMem_empty, ite_false, sub_zero, empty_union, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [← h, mean, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x o = u <;> simp [ok, prob, hx]

/-- The bound for three rows. The mean over the labels of row `o` is needed here. -/
lemma three_rows (hn : Fintype.card I = 3) :
    1 / 4 ≤ ∑ u, P o u * mean P (ok G (fun _ ↦ near G u) (univ.erase o)) := by
  have hc : #(univ.erase o) = 2 := by rw [card_erase_of_mem (mem_univ o), card_univ, hn]
  obtain ⟨i, j, hij, e⟩ := card_eq_two.mp hc
  have hio : i ∈ univ.erase o := e ▸ mem_insert_self i {j}
  have hjo : j ∈ univ.erase o := e ▸ mem_insert_of_mem (mem_singleton_self j)
  have hi := ne_of_mem_erase hio
  have hj := ne_of_mem_erase hjo
  have key (u : V) : 1 - rowLoad G P i u - rowLoad G P j u - link G P i j ≤
      mean P (ok G (fun _ ↦ near G u) (univ.erase o)) := by
    let l (i j : I) : ℝ := 4 * link G (unblocked (fun _ ↦ near G u) P) i j
    have hl (i j : I) : l i j = l j i := by simp only [l, link_symm]
    have h := two_pow_mul_mean (B := fun _ ↦ near G u) h1 one subset_rfl
    change _ = val _ l _ at h
    have ei : ({i, j} : Finset I).erase i = {j} := by simp [hij]
    rw [hc, e, val_eq hl (mem_insert_self i {j}), expand, ei, val_eq hl (mem_singleton_self j),
      expand] at h
    simp only [erase_singleton, sum_empty, sum_singleton, val_empty, sum_near, l] at h
    have h2 : link G (unblocked (fun _ ↦ near G u) P) i j ≤ link G P i j := by
      refine sum_le_sum fun v _ ↦ mul_le_mul ?_ (rowLoad_unblocked_le h0 j v)
        (rowLoad_nonneg (unblocked_nonneg h0) j v) (h0 i v)
      unfold unblocked
      split_ifs
      exacts [h0 i v, le_rfl]
    rw [e]
    linarith [mul_nonneg (rowLoad_nonneg (G := G) h0 i u) (rowLoad_nonneg (G := G) h0 j u)]
  have le : 1 - link G P o i - link G P o j - link G P i j ≤
      ∑ u, P o u * mean P (ok G (fun _ ↦ near G u) (univ.erase o)) := by
    have h2 : ∑ u, P o u * (1 - rowLoad G P i u - rowLoad G P j u - link G P i j) =
        1 - link G P o i - link G P o j - link G P i j := by
      simp only [mul_sub, sum_sub_distrib, mul_one, h1, ← sum_mul, one_mul, link]
    rw [← h2]
    exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (key u) (h0 o u)
  have h2 : link G P o i + link G P o j ≤ 1 / 2 := by
    have : ∑ u, P o u * (rowLoad G P i u + rowLoad G P j u) ≤ ∑ u, P o u * (1 / 2) := by
      refine sum_le_sum fun u _ ↦ ?_
      by_cases hu : P o u = 0
      · simp [hu]
      have := half.sum_le h0 hu (notMem_erase o univ)
      rw [e, sum_pair hij] at this
      exact mul_le_mul_of_nonneg_left this (h0 o u)
    simpa only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, link] using this
  have h3 {i j : I} (hio : i ∈ univ.erase o) (hj : j ≠ o) (hij : i ≠ j) :
      2 * link G P o i + 2 * link G P i j ≤ 1 := by
    have hi := ne_of_mem_erase hio
    have h4 := sum_le_sum_of_subset_of_nonneg (f := share G P i)
      (insert_subset (mem_erase.mpr ⟨hi.symm, mem_univ o⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)))
      fun k _ _ ↦ share_nonneg h0 i k
    rw [sum_pair hj.symm] at h4
    have h5 := (sum_share_le h0 one hio).trans_eq (h1 i)
    have h6 := link_le_share (G := G) h0 fun u hu ↦ half.rowLoad_le h0 hi hu
    have h7 := link_le_share (G := G) h0 fun u hu ↦ half.rowLoad_le h0 hij hu
    rw [link_symm o i]
    linarith
  have h4 := h3 hio hj hij
  have h5 := h3 hjo hi hij.symm
  rw [link_symm j i] at h5
  linarith

/-- **The probability of no conflict.** -/
theorem two_div_le_of_one_arbitrary : 2 / 2 ^ Fintype.card I ≤
    ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  rw [sum_eq_draw h1 o]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨o⟩).ne'
  have e : (2 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n := by
    rw [pow_succ, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hn, e]
  by_cases n2 : n = 2
  · subst n2
    exact le_trans (by norm_num) (three_rows h0 h1 one half hn)
  have h2 : ∑ u, P o u * (1 / 2 ^ n) = 1 / 2 ^ n := by rw [← sum_mul, h1, one_mul]
  rw [← h2]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases hu : P o u = 0
  · simp [hu]
  refine mul_le_mul_of_nonneg_left ?_ (h0 o u)
  by_cases n0 : n = 0
  · have hs : univ.erase o = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem (mem_univ o), card_univ, hn, n0]
    rw [hs, n0, pow_zero, div_one]
    refine (mean_const h1 1).symm.trans_le (congrArg (mean P) (funext fun x ↦ ?_)).le
    simp [ok]
  · refine le_trans ?_ (le_mean_near h0 h1 one half hn n0 n2 u)
    gcongr
    linarith [half.sum_le h0 hu (notMem_erase o univ)]

end ClearRows
