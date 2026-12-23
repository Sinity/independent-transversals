module

public import ClearSets.ManyClear.Clear
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioned laws

`part μ M k` is the weight of the labels of the row `k` in the set `M`, and `cond μ M` is the law of
the labels under the condition that no label is in `M`. `prob μ G S l` is the probability that the
row `l` is clear among the rows in `S`.

* `mean_avoid`: means under the condition.
* `sum_prob_le`: the condition changes the sum of the probabilities by at most `3 / 2` of the
  weight of `M`.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}
  {M N : Set (I × V)}

/-- The weight of the labels of the row `k` in `M`. -/
noncomputable def part (μ : I → V → ℝ) (M : Set (I × V)) (k : I) : ℝ :=
  ∑ v, if (k, v) ∈ M then μ k v else 0

/-- The law of the labels under the condition that they are not in `M`. -/
noncomputable def cond (μ : I → V → ℝ) (M : Set (I × V)) (k : I) (v : V) : ℝ :=
  if (k, v) ∈ M then 0 else μ k v / (1 - part μ M k)

/-- The indicator that no label is in `M`. -/
noncomputable def avoid (M : Set (I × V)) (x : I → V) : ℝ := if ∀ k, (k, x k) ∉ M then 1 else 0

/-- The probability that the row `l` has no conflict with the rows in `S`. -/
noncomputable def prob (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (S : Finset I) (l : I) : ℝ :=
  ∑ u, μ l u * ∏ k ∈ S, (1 - part μ (nbr G (l, u)) k)

omit [Fintype V] in
lemma avoid_eq_one {x : I → V} (h : ∀ k, (k, x k) ∉ M) : avoid M x = 1 := ite_eq_left h

omit [Fintype V] in
lemma avoid_eq_zero {x : I → V} (h : ¬ ∀ k, (k, x k) ∉ M) : avoid M x = 0 := ite_eq_right h

lemma load_eq (p : I × V) (k : I) : load μ G p k = part μ (nbr G p) k :=
  sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl

lemma free_eq [Fintype I] (i : I) : free μ G i = prob μ G univ i := by
  simp only [free, prob, load_eq]

section Law

variable (h : Law μ)
include h

lemma part_nonneg (M : Set (I × V)) (k : I) : 0 ≤ part μ M k :=
  sum_nonneg fun v _ ↦ by split_ifs; exacts [h.nonneg k v, le_rfl]

lemma part_le_one (M : Set (I × V)) (k : I) : part μ M k ≤ 1 := by
  rw [← h.sum_one k]
  exact sum_le_sum fun v _ ↦ by split_ifs; exacts [le_rfl, h.nonneg k v]

lemma part_mono (hMN : M ⊆ N) (k : I) : part μ M k ≤ part μ N k :=
  sum_le_sum fun v _ ↦ by
    by_cases hv : (k, v) ∈ M
    · rw [ite_eq_left hv, ite_eq_left (hMN hv)]
    · rw [ite_eq_right hv]
      split_ifs
      exacts [h.nonneg k v, le_rfl]

lemma part_union_le (M N : Set (I × V)) (k : I) :
    part μ (M ∪ N) k ≤ part μ M k + part μ N k := by
  rw [part, part, part, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  have := h.nonneg k v
  by_cases h1 : (k, v) ∈ M <;> by_cases h2 : (k, v) ∈ N <;> simp [h1, h2, this]

lemma one_sub_part (M : Set (I × V)) (k : I) :
    1 - part μ M k = ∑ v, if (k, v) ∈ M then 0 else μ k v := by
  rw [← h.sum_one k, part, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp

lemma cond_law (hM : ∀ k, part μ M k < 1) : Law (cond μ M) := by
  refine ⟨fun k v ↦ ?_, fun k ↦ ?_⟩
  · rw [cond]
    split_ifs
    exacts [le_rfl, div_nonneg (h.nonneg k v) (sub_nonneg.mpr (hM k).le)]
  · have e (v : V) : cond μ M k v = (if (k, v) ∈ M then 0 else μ k v) / (1 - part μ M k) := by
      rw [cond]
      split_ifs <;> simp
    simp only [e]
    rw [← sum_div, ← one_sub_part h, div_self (sub_pos.mpr (hM k)).ne']

lemma cond_le (hM : ∀ k, part μ M k ≤ 1 / 2) (k : I) (v : V) : cond μ M k v ≤ 2 * μ k v := by
  have h0 := h.nonneg k v
  rw [cond]
  split_ifs
  · positivity
  · rw [div_le_iff₀ (by linarith [hM k])]
    nlinarith [hM k]

lemma cond_part (hM : ∀ k, part μ M k < 1) (k : I) :
    1 - part (cond μ M) N k = (1 - part μ (M ∪ N) k) / (1 - part μ M k) := by
  rw [one_sub_part (cond_law h hM), one_sub_part h, sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : (k, v) ∈ M <;> by_cases h2 : (k, v) ∈ N <;> simp [cond, h1, h2]

lemma cond_cond (hM : ∀ k, part μ M k < 1) : cond (cond μ M) N = cond μ (M ∪ N) := by
  ext k v
  have h1 := (sub_pos.mpr (hM k)).ne'
  rw [cond, cond_part h hM, cond, cond]
  by_cases h2 : (k, v) ∈ M <;> by_cases h3 : (k, v) ∈ N <;> simp [h2, h3]
  rw [div_div_div_cancel_right₀ h1]

variable [Fintype I]

/-- A product of functions of single labels. -/
lemma mean_prod (S : Finset I) (f : I → V → ℝ) :
    mean μ (fun x ↦ ∏ k ∈ S, f k (x k)) = ∏ k ∈ S, ∑ v, μ k v * f k v := by
  have e (x : I → V) : (∏ k, μ k (x k)) * ∏ k ∈ S, f k (x k) =
      ∏ k, μ k (x k) * if k ∈ S then f k (x k) else 1 := by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  rw [mean, sum_congr rfl fun x _ ↦ e x, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ ↦ univ)
    fun k v ↦ μ k v * if k ∈ S then f k v else 1, ← prod_subset (subset_univ S) fun k _ hk ↦ by
      simp [hk, h.sum_one]]
  exact prod_congr rfl fun k hk ↦ by simp [hk]

omit h in
/-- **Means under the condition** that no label is in `M`. -/
lemma mean_avoid (hM : ∀ k, part μ M k < 1) (F : (I → V) → ℝ) :
    mean μ (fun x ↦ avoid M x * F x) =
      (∏ k, (1 - part μ M k)) * mean (cond μ M) F := by
  rw [mean, mean, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  by_cases hx : ∀ k, (k, x k) ∉ M
  · rw [avoid_eq_one hx, mul_one]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [cond, ite_eq_right (hx k), mul_div_cancel₀ _ (sub_pos.mpr (hM k)).ne']
  · rw [avoid_eq_zero hx, mul_zero]
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    exact (prod_eq_zero (mem_univ k) (by simp [cond, hk])).symm

/-- If all labels of a row are in `M`, the condition has probability zero. -/
lemma mean_avoid_eq_zero {k : I} (hM : 1 ≤ part μ M k) (F : (I → V) → ℝ) :
    mean μ (fun x ↦ avoid M x * F x) = 0 := by
  refine sum_eq_zero fun x _ ↦ ?_
  dsimp only
  by_cases hx : ∀ k, (k, x k) ∉ M
  · have h1 : ∑ v, (if (k, v) ∈ M then 0 else μ k v) ≤ 0 := by
      rw [← one_sub_part h]
      linarith
    have h2 (v : V) : 0 ≤ if (k, v) ∈ M then 0 else μ k v := by
      split_ifs
      exacts [le_rfl, h.nonneg k v]
    have h3 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ h2 v).mp
      (h1.antisymm (sum_nonneg fun v _ ↦ h2 v)) (x k) (mem_univ _)
    rw [ite_eq_right (hx k)] at h3
    rw [prod_eq_zero (mem_univ k) h3, zero_mul]
  · rw [avoid_eq_zero hx, zero_mul, mul_zero]

end Law

section Prob

lemma prod_sub_prod_le {S : Finset I} {a b : I → ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) :
    ∏ k ∈ S, a k - ∏ k ∈ S, b k ≤ ∑ k ∈ S, max (a k - b k) 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [prod_insert hk, prod_insert hk, sum_insert hk]
    have h1 : 0 ≤ ∏ k ∈ S, a k := prod_nonneg fun k _ ↦ (ha k).1
    have h2 : ∏ k ∈ S, a k ≤ 1 := prod_le_one₀ (fun k _ ↦ (ha k).1) fun k _ ↦ (ha k).2
    have h3 : (a k - b k) * ∏ k ∈ S, a k ≤ max (a k - b k) 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h1).trans
        (mul_le_of_le_one_right (le_max_right _ _) h2)
    have h4 : b k * (∏ k ∈ S, a k - ∏ k ∈ S, b k) ≤ ∑ k ∈ S, max (a k - b k) 0 := by
      have h5 : 0 ≤ ∑ k ∈ S, max (a k - b k) 0 := sum_nonneg fun k _ ↦ le_max_right _ _
      exact (mul_le_mul_of_nonneg_left ih (hb k).1).trans (mul_le_of_le_one_left h5 (hb k).2)
    linarith

/-- The probability that a row is clear. -/
lemma mean_clear [Fintype I] (h : Law μ) (hG : ∀ p q, G.Adj p q → p.1 ≠ q.1) {S : Finset I} {l : I}
    (hl : l ∈ S) : mean μ (fun x ↦ if l ∈ clear G S x then 1 else 0) = prob μ G S l := by
  rw [mean_row h l, prob]
  refine sum_congr rfl fun u _ ↦ congrArg _ ?_
  have e (x : I → V) : (if l ∈ clear G S (update x l u) then (1 : ℝ) else 0) =
      ∏ k ∈ S, if G.Adj (l, u) (k, x k) then 0 else 1 := by
    have h1 (k : I) : G.Adj (l, u) (k, update x l u k) ↔ G.Adj (l, u) (k, x k) := by
      by_cases hk : k = l
      · subst hk
        exact ⟨fun h ↦ (hG _ _ h rfl).elim, fun h ↦ (hG _ _ h rfl).elim⟩
      · rw [update_of_ne hk]
    simp only [mem_clear, hl, true_and, update_self, h1]
    split_ifs with h2
    · exact (prod_eq_one fun k hk ↦ ite_eq_right (h2 k hk)).symm
    · push Not at h2
      obtain ⟨k, hk, h3⟩ := h2
      exact (prod_eq_zero (f := fun k ↦ if G.Adj (l, u) (k, x k) then (0 : ℝ) else 1) hk
        (ite_eq_left h3)).symm
  simp only [e]
  rw [mean_prod h S fun k v ↦ if G.Adj (l, u) (k, v) then 0 else 1]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [one_sub_part h]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_ite, mul_zero, mul_one]
  exact if_congr Iff.rfl rfl rfl

variable [Fintype I] (h : System μ G)
include h

lemma System.sum_part (p : I × V) : ∑ k, part μ (nbr G p) k ≤ 1 / 2 := by
  simpa only [load_eq] using h.sum_load p

/-- **The influence of a condition** on the probabilities of the clear rows. -/
theorem sum_prob_le (hM : ∀ k, part μ M k < 1) {R S : Finset I} (hS : S ⊆ R) :
    ∑ l ∈ S, prob μ G R l ≤
      ∑ l ∈ S, prob (cond μ M) G S l + 3 / 2 * ∑ k, part μ M k := by
  have hL := h.law
  have hC := cond_law hL hM
  have fac {ν : I → V → ℝ} (hν : Law ν) (p : I × V) (k : I) :
      0 ≤ 1 - part ν (nbr G p) k ∧ 1 - part ν (nbr G p) k ≤ 1 :=
    ⟨sub_nonneg.mpr (part_le_one hν _ k), sub_le_self _ (part_nonneg hν _ k)⟩
  let up (k : I) (v : V) : ℝ := if (k, v) ∈ M then 0 else cond μ M k v - μ k v
  have up0 (k : I) (v : V) : 0 ≤ up k v := by
    simp only [up]
    split_ifs with hv
    · exact le_rfl
    · rw [cond, ite_eq_right hv, sub_nonneg]
      exact le_div_self (hL.nonneg k v) (sub_pos.mpr (hM k)) (sub_le_self _ (part_nonneg hL M k))
  have up1 (k : I) : ∑ v, up k v = part μ M k := by
    have e (v : V) : up k v = cond μ M k v - if (k, v) ∈ M then 0 else μ k v := by
      simp only [up]
      split_ifs with hv
      · simp [cond, hv]
      · rfl
    simp only [e]
    rw [sum_sub_distrib, hC.sum_one, ← one_sub_part hL]
    ring
  -- One row.
  have row (l : I) : prob μ G R l ≤ prob (cond μ M) G S l + part μ M l +
      ∑ u, ∑ k, ∑ v, μ l u * if G.Adj (l, u) (k, v) then up k v else 0 := by
    rw [prob, prob, part, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    set A := ∏ k ∈ R, (1 - part μ (nbr G (l, u)) k)
    set A' := ∏ k ∈ S, (1 - part μ (nbr G (l, u)) k)
    set C := ∏ k ∈ S, (1 - part (cond μ M) (nbr G (l, u)) k)
    have h1 : A ≤ A' := prod_le_prod_of_subset_of_le_one₀ hS (fun k _ ↦ (fac hL _ k).1)
      fun k _ _ ↦ (fac hL _ k).2
    have h2 : A' - C ≤ ∑ k, ∑ v, if G.Adj (l, u) (k, v) then up k v else 0 := by
      refine (prod_sub_prod_le (fac hL (l, u)) (fac hC (l, u))).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun k _ _ ↦ le_max_right _ _).trans
        (sum_le_sum fun k _ ↦ max_le ?_ (sum_nonneg fun v _ ↦ ?_))
      · rw [sub_sub_sub_cancel_left, part, part, ← sum_sub_distrib]
        refine sum_le_sum fun v _ ↦ ?_
        by_cases hA : G.Adj (l, u) (k, v)
        · have hA' : (k, v) ∈ nbr G (l, u) := hA
          rw [ite_eq_left hA, ite_eq_left hA', ite_eq_left hA']
          simp only [up]
          split_ifs with hv
          · simp [cond, hv, hL.nonneg k v]
          · exact le_rfl
        · have hA' : (k, v) ∉ nbr G (l, u) := hA
          rw [ite_eq_right hA, ite_eq_right hA', ite_eq_right hA', sub_zero]
      · split_ifs
        exacts [up0 k v, le_rfl]
    have C0 : 0 ≤ C := prod_nonneg fun k _ ↦ (fac hC _ k).1
    have C1 : C ≤ 1 := prod_le_one₀ (fun k _ ↦ (fac hC _ k).1) fun k _ ↦ (fac hC _ k).2
    have h3 : μ l u * C ≤ cond μ M l u * C + if (l, u) ∈ M then μ l u else 0 := by
      have h4 := up0 l u
      simp only [up] at h4
      split_ifs at h4 ⊢ with hu
      · have := mul_le_of_le_one_right (hL.nonneg l u) C1
        have := mul_nonneg (hC.nonneg l u) C0
        linarith
      · have := mul_nonneg h4 C0
        linarith
    have h5 := mul_le_mul_of_nonneg_left (show
      A ≤ C + ∑ k, ∑ v, if G.Adj (l, u) (k, v) then up k v else 0
      by linarith) (hL.nonneg l u)
    simp only [← mul_sum]
    linarith
  -- The sum over the rows uses the loads of the labels in `up`.
  have h6 : ∑ l, ∑ u, ∑ k, ∑ v, μ l u * (if G.Adj (l, u) (k, v) then up k v else 0) ≤
      1 / 2 * ∑ k, part μ M k := by
    have e : ∑ l, ∑ u, ∑ k, ∑ v, μ l u * (if G.Adj (l, u) (k, v) then up k v else 0) =
        ∑ k, ∑ v, up k v * ∑ l, part μ (nbr G (k, v)) l := by
      simp only [part, mul_sum]
      rw [sum_congr rfl fun l _ ↦ sum_comm, sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sum_congr rfl fun l _ ↦ sum_comm, sum_comm]
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun u _ ↦ ?_
      by_cases hA : G.Adj (l, u) (k, v)
      · rw [ite_eq_left hA, ite_eq_left (show (l, u) ∈ nbr G (k, v) from hA.symm), mul_comm]
      · rw [ite_eq_right hA, ite_eq_right (show (l, u) ∉ nbr G (k, v) from fun h ↦ hA h.symm),
          mul_zero, mul_zero]
    rw [e, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← up1, mul_sum]
    exact sum_le_sum fun v _ ↦ (mul_le_mul_of_nonneg_left (h.sum_part (k, v)) (up0 k v)).trans
      (mul_comm _ _).le
  have h7 := sum_le_sum fun l (_ : l ∈ S) ↦ row l
  rw [sum_add_distrib, sum_add_distrib] at h7
  have h8 : ∑ l ∈ S, part μ M l ≤ ∑ l, part μ M l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun l _ _ ↦ part_nonneg hL M l
  have h9 := (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun l _ _ ↦
    sum_nonneg fun u _ ↦ sum_nonneg fun k _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (hL.nonneg l u) (by split_ifs; exacts [up0 k v, le_rfl])).trans h6
  linarith

end Prob

end ClearSets
