module

public import ClearRows.Groups.Matchings
public import ClearRows.Groups.ThreeSimple
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple rows and any number of arbitrary rows

The rows `.inl j` are simple, and the rows `.inr k` are arbitrary. There are no conflicts inside the
two groups.

* `columns`: the weights of the conflicts satisfy the conditions `Columns`.
* `prob_eq`: the probability of no conflict is the mean of a product.
* `two_div_le`: Theorem B.3, if each arbitrary row has conflicts with at most two simple rows.
* `two_div_le_of_card_le`: Theorem B.3 for at most three simple rows.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset

variable {J K V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : J ⊕ K → V → ℝ)

open scoped Classical in
/-- The weight of the labels of row `j` that are in conflict with the label `v` of the arbitrary row
`k`. It is zero if `v` has weight zero. -/
noncomputable def loadIn (k : K) (j : J) (v : V) : ℝ :=
  if P (.inr k) v = 0 then 0 else ∑ u, P (.inl j) u * if G.Adj u v then 1 else 0

open scoped Classical in
/-- The weight of the labels of row `j` that have conflicts with the row `k`. -/
noncomputable def weightIn (k : K) (j : J) : ℝ :=
  ∑ u, if ∃ v, P (.inr k) v ≠ 0 ∧ G.Adj u v then P (.inl j) u else 0

/-- The conditions for the rows. -/
structure Rows [Fintype J] [Fintype K] : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_one : ∀ i, ∑ u, P i u = 1
  left : ∀ j j' u u', P (.inl j) u ≠ 0 → P (.inl j') u' ≠ 0 → j ≠ j' → ¬ G.Adj u u'
  right : ∀ k k' v v', P (.inr k) v ≠ 0 → P (.inr k') v' ≠ 0 → k ≠ k' → ¬ G.Adj v v'
  one_row : ∀ j k k' u v v', P (.inl j) u ≠ 0 → P (.inr k) v ≠ 0 → P (.inr k') v' ≠ 0 →
    G.Adj u v → G.Adj u v' → k = k'
  half_left : ∀ j u, P (.inl j) u ≠ 0 →
    ∑ k, ∑ v, P (.inr k) v * (if G.Adj u v then 1 else 0) ≤ 1 / 2
  half_right : ∀ k v, P (.inr k) v ≠ 0 →
    ∑ j, ∑ u, P (.inl j) u * (if G.Adj u v then 1 else 0) ≤ 1 / 2

variable [Fintype J] [Fintype K] {G P} (h : Rows G P)
include h

/-- The conditions for the weights of the conflicts. -/
lemma columns : Columns (fun k ↦ P (.inr k)) (loadIn G P) (weightIn G P) := by
  classical
  have c0 (u v : V) : (0 : ℝ) ≤ if G.Adj u v then 1 else 0 := by split_ifs <;> norm_num
  refine ⟨fun k ↦ h.nonneg _, fun k ↦ h.sum_one _, fun k j v ↦ ?_, fun k j v ↦ ?_, fun k v ↦ ?_,
    fun k j ↦ ?_, fun j ↦ ?_⟩
  · unfold loadIn
    split_ifs
    exacts [le_rfl, sum_nonneg fun u _ ↦ mul_nonneg (h.nonneg _ _) (c0 u v)]
  · unfold loadIn weightIn
    split_ifs with hv
    · exact sum_nonneg fun u _ ↦ by split_ifs; exacts [h.nonneg _ _, le_rfl]
    · refine sum_le_sum fun u _ ↦ ?_
      by_cases huv : G.Adj u v
      · rw [ite_eq_left huv, mul_one, ite_eq_left ⟨v, hv, huv⟩]
      · rw [ite_eq_right huv, mul_zero]
        split_ifs
        exacts [h.nonneg _ _, le_rfl]
  · unfold loadIn
    split_ifs with hv
    · simp
    · exact h.half_right k v hv
  · have e : avg (fun k ↦ P (.inr k)) (loadIn G P) k j =
        ∑ u, P (.inl j) u * ∑ v, P (.inr k) v * if G.Adj u v then 1 else 0 := by
      have (v : V) : P (.inr k) v * loadIn G P k j v =
          ∑ u, P (.inl j) u * (P (.inr k) v * if G.Adj u v then 1 else 0) := by
        unfold loadIn
        split_ifs with hv
        · simp [hv]
        · rw [mul_sum]
          exact sum_congr rfl fun u _ ↦ by ring
      simp only [avg, this]
      rw [sum_comm]
      simp only [mul_sum]
    rw [e, weightIn, sum_div]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases hu : P (.inl j) u = 0
    · simp [hu]
    split_ifs with hk
    · rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.half_left j u hu)) (h.nonneg _ _)
      exact single_le_sum (f := fun k ↦ ∑ v, P (.inr k) v * if G.Adj u v then 1 else 0)
        (fun k _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (h.nonneg _ _) (c0 u v)) (mem_univ k)
    · push Not at hk
      rw [sum_eq_zero fun v _ ↦ ?_, mul_zero, zero_div]
      by_cases hv : P (.inr k) v = 0
      · rw [hv, zero_mul]
      · rw [ite_eq_right (hk v hv), mul_zero]
  · unfold weightIn
    rw [sum_comm, ← h.sum_one (.inl j)]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases hu : P (.inl j) u = 0
    · simp [hu]
    by_cases hk : ∃ k, ∃ v, P (.inr k) v ≠ 0 ∧ G.Adj u v
    · obtain ⟨k, v, hv, huv⟩ := hk
      rw [sum_eq_single_of_mem k (mem_univ k) fun k' _ hk' ↦ ite_eq_right fun ⟨v', hv', huv'⟩ ↦
        hk' (h.one_row j k' k u v' v hu hv' hv huv' huv)]
      split_ifs
      exacts [le_rfl, h.nonneg _ _]
    · rw [sum_eq_zero fun k _ ↦ ite_eq_right fun hv ↦ hk ⟨k, hv⟩]
      exact h.nonneg _ _

/-- **The probability of no conflict** is the mean of a product. -/
theorem prob_eq [DecidableEq J] [DecidableEq K] :
    ∑ x : J ⊕ K → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) =
      value (fun k ↦ P (.inr k)) (loadIn G P) univ := by
  classical
  have inner (y : K → V) (hy : ∀ k, P (.inr k) (y k) ≠ 0) (j : J) :
      free (loadIn G P) j y = ∑ u, P (.inl j) u * if ∀ k, ¬ G.Adj u (y k) then 1 else 0 := by
    simp only [free, loadIn, ite_eq_right (hy _)]
    refine (congrArg (· - _) (h.sum_one (.inl j)).symm).trans ?_
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hu : P (.inl j) u = 0
    · simp [hu]
    by_cases hk : ∃ k, G.Adj u (y k)
    · obtain ⟨k, hk⟩ := hk
      rw [sum_eq_single_of_mem k (mem_univ k) fun k' _ hk' ↦ by
        rw [ite_eq_right fun h' ↦ hk' (h.one_row j k' k u _ _ hu (hy k') (hy k) h' hk), mul_zero],
        ite_eq_left hk, ite_eq_right fun h' ↦ h' k hk]
      ring
    · push Not at hk
      rw [sum_eq_zero fun k _ ↦ by rw [ite_eq_right (hk k), mul_zero], ite_eq_left hk]
      ring
  rw [sum_filter, ← (Equiv.sumArrowEquivProdArrow J K V).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, value, mean]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∃ k, P (.inr k) (y k) = 0
  · obtain ⟨k, hk⟩ := hy
    have h0 : ∏ k, P (.inr k) (y k) = 0 := prod_eq_zero (mem_univ k) hk
    rw [prob, h0, zero_mul]
    refine sum_eq_zero fun x _ ↦ ?_
    rw [Fintype.prod_sum_type]
    simp [h0]
  push Not at hy
  simp only [inner y hy]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.prod_sum_type, prod_mul_distrib, prob]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  by_cases hx : ∃ j, P (.inl j) (x j) = 0
  · obtain ⟨j, hj⟩ := hx
    have h0 : ∏ j, P (.inl j) (x j) = 0 := prod_eq_zero (mem_univ j) hj
    simp [h0]
  push Not at hx
  have e : (∀ a b, ¬ G.Adj ((Equiv.sumArrowEquivProdArrow J K V).symm (x, y) a)
      ((Equiv.sumArrowEquivProdArrow J K V).symm (x, y) b)) ↔ ∀ j k, ¬ G.Adj (x j) (y k) := by
    refine ⟨fun h' j k ↦ h' (.inl j) (.inr k), fun h' ↦ ?_⟩
    rintro (j | k) (j' | k')
    · rcases eq_or_ne j j' with rfl | hj
      · exact G.loopless.irrefl _
      · exact h.left j j' _ _ (hx j) (hx j') hj
    · exact h' j k'
    · exact fun h'' ↦ h' j' k h''.symm
    · rcases eq_or_ne k k' with rfl | hk
      · exact G.loopless.irrefl _
      · exact h.right k k' _ _ (hy k) (hy k') hk
  rw [if_congr e rfl rfl, prod_ite_zero]
  simp only [prod_const_one, mem_univ, true_implies]
  split_ifs <;> ring

omit [Fintype J] [Fintype K] h in
/-- An arbitrary row that has no conflicts with the row `j`. -/
lemma loadIn_eq_zero {k : K} {j : J}
    (hk : ¬ ∃ u v, P (.inl j) u ≠ 0 ∧ P (.inr k) v ≠ 0 ∧ G.Adj u v) : loadIn G P k j = 0 := by
  funext v
  unfold loadIn
  split_ifs with hv
  · rfl
  · refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : P (.inl j) u = 0
    · rw [hu, zero_mul]
    · rw [ite_eq_right fun huv ↦ hk ⟨u, v, hu, hv, huv⟩, mul_zero]

omit [Fintype K] h in
/-- An arbitrary row that has conflicts with at most two of the simple rows. -/
lemma loadIn_eq_zero_of_two {k : K}
    (two : {j | ∃ u v, P (.inl j) u ≠ 0 ∧ P (.inr k) v ≠ 0 ∧ G.Adj u v}.ncard ≤ 2) (i j l : J)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    loadIn G P k i = 0 ∨ loadIn G P k j = 0 ∨ loadIn G P k l = 0 := by
  by_contra! hk
  have mem {j : J} (h0 : loadIn G P k j ≠ 0) :
      j ∈ {j | ∃ u v, P (.inl j) u ≠ 0 ∧ P (.inr k) v ≠ 0 ∧ G.Adj u v} :=
    by_contra fun h' ↦ h0 (loadIn_eq_zero h')
  have h3 := (Set.ncard_le_ncard (Set.insert_subset (mem hk.1) (Set.insert_subset (mem hk.2.1)
    (Set.singleton_subset_iff.mpr (mem hk.2.2)))) (Set.toFinite _)).trans two
  rw [Set.ncard_eq_three.mpr ⟨i, j, l, hij, hil, hjl, rfl⟩] at h3
  omega

/-- **Theorem B.3.** Each arbitrary row has conflicts with at most two of the simple rows. -/
theorem two_div_le [DecidableEq J] [DecidableEq K] [Nonempty J]
    (two : ∀ k, {j | ∃ u v, P (.inl j) u ≠ 0 ∧ P (.inr k) v ≠ 0 ∧ G.Adj u v}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card J ≤
      ∑ x : J ⊕ K → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  rw [prob_eq h]
  exact (columns h).le_value_of_two fun k ↦ loadIn_eq_zero_of_two (two k)

/-- **At most three simple rows** and any number of arbitrary rows. -/
theorem two_div_le_of_card_le [DecidableEq J] [DecidableEq K] [Nonempty J]
    (three : Fintype.card J ≤ 3) : 2 / 4 ^ Fintype.card J ≤
      ∑ x : J ⊕ K → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  rw [prob_eq h]
  exact (columns h).le_value_of_card_le three

end ClearRows.Groups
