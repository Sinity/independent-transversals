module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pairs and rings: the comparison of weights

`w i j` is the weight of the labels of row `i` that have their main load in row `j`, and `M i j`
the weight of the conflicts between these labels and those of row `j` with main row `i`. If the
defects `t i j` are small in total, then almost the whole weight of the conflicts lies on heavy
pairs and on edges between good rows, and a good row has exactly two edges (`Main.two_big`,
`Main.kept_bound`).
-/

@[expose] public section

namespace ClearSets.PairsRings

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- One label with loads `p j ≤ P` and `s = ∑ j, p j ≤ 1 / 2`. -/
theorem prod_ge {κ : Type*} (S : Finset κ) (p : κ → ℝ) {P : ℝ} (h0 : ∀ j ∈ S, 0 ≤ p j)
    (hP : ∀ j ∈ S, p j ≤ P) (hs : ∑ j ∈ S, p j ≤ 1/2) :
    1 - ∑ j ∈ S, p j + 2/5 * (∑ j ∈ S, p j) * (∑ j ∈ S, p j - P) ≤ ∏ j ∈ S, (1 - p j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha] at hs ⊢
    rw [prod_insert ha]
    have h1 := h0 a (mem_insert_self a S)
    have h2 := hP a (mem_insert_self a S)
    have h3 : 0 ≤ ∑ j ∈ S, p j := sum_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    have h4 := ih (fun j hj => h0 j (mem_insert_of_mem hj))
      (fun j hj => hP j (mem_insert_of_mem hj)) (by linarith)
    generalize ∑ j ∈ S, p j = s at *
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - p a))
    have h5 : 0 ≤ s * (1/5 - 2/5*s) := mul_nonneg h3 (by linarith)
    have h6 : 0 ≤ s * P := mul_nonneg h3 (h1.trans h2)
    have h7 : 0 ≤ p a * (s * (1/5 - 2/5*s) + 2/5 * (s*P) + 2/5 * (P - p a)) :=
      mul_nonneg h1 (by linarith)
    nlinarith

/-- Inequality (4). -/
theorem one_label (p : ι → ℝ) (j : ι) (h0 : ∀ i, 0 ≤ p i) (hj : ∀ i, p i ≤ p j)
    (hs : ∑ i, p i ≤ 1/2) :
    1/2 - ∑ i, p i + 2 * (∑ i, p i - p j) ≤ 12 * (∏ i, (1 - p i) - 1/2) := by
  have h1 := prod_ge univ p (fun i _ => h0 i) (fun i _ => hj i) hs
  have h2 := single_le_sum (fun i _ => h0 i) (mem_univ j)
  have h3 := h0 j
  generalize ∑ i, p i = s at *
  have h4 : 0 ≤ (1/2 - s) * (1/2 - (s - p j)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The weights `w` and `M` of the main conflicts. -/
structure Main (w M : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  symm : ∀ i j, M i j = M j i
  le_half : ∀ i j, M i j ≤ w i j / 2
  le_mul : ∀ i j, M i j ≤ w i j * w j i
  sum_eq : ∀ i, ∑ j, w i j = 1

/-- The defect of a pair of rows. -/
noncomputable def defect (w M : ι → ι → ℝ) (i j : ι) : ℝ :=
  (w i j / 2 - M i j) + (w j i / 2 - M j i)

/-- The defect of a row. -/
noncomputable def total (w M : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, defect w M i j

/-- A row in a heavy pair. -/
def Heavy (M : ι → ι → ℝ) (i : ι) : Prop := ∃ j, 5/16 < M i j

/-- A row in no heavy pair and with a small defect. -/
def Good (w M : ι → ι → ℝ) (i : ι) : Prop := ¬ Heavy M i ∧ total w M i < 1/16

namespace Main

variable {w M : ι → ι → ℝ} (h : Main w M)
include h

theorem w_nonneg (i j : ι) : 0 ≤ w i j := by linarith [h.nonneg i j, h.le_half i j]

theorem defect_nonneg (i j : ι) : 0 ≤ defect w M i j := by
  unfold defect
  linarith [h.le_half i j, h.le_half j i]

theorem total_nonneg (i : ι) : 0 ≤ total w M i := sum_nonneg fun j _ => h.defect_nonneg i j

theorem sum_defect_le (i : ι) (S : Finset ι) : ∑ j ∈ S, defect w M i j ≤ total w M i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => h.defect_nonneg i j

theorem sum_w_le (i : ι) (S : Finset ι) : ∑ j ∈ S, w i j ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => h.w_nonneg i j).trans_eq (h.sum_eq i)

theorem w_add_le (i : ι) {j k : ι} (hjk : j ≠ k) : w i j + w i k ≤ 1 := by
  simpa [sum_pair hjk] using h.sum_w_le i {j, k}

theorem defect_add_le (i : ι) {j k : ι} (hjk : j ≠ k) :
    defect w M i j + defect w M i k ≤ total w M i := by
  simpa [sum_pair hjk] using h.sum_defect_le i {j, k}

/-- Inequality (6). -/
theorem mul_le_defect {i j : ι} (hM : M i j ≤ 1/4) : M i j * (1 - 4 * M i j) ≤ defect w M i j := by
  have h0 := h.nonneg i j
  have h1 := h.le_half i j
  have h2 := h.le_half j i
  have h3 := h.le_mul i j
  unfold defect
  rw [← h.symm i j] at h2 ⊢
  generalize M i j = m at *
  obtain ⟨a, ha⟩ : ∃ a, a = w i j / 2 - m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w j i / 2 - m := ⟨_, rfl⟩
  rw [show w i j = 2 * (m + a) by linarith, show w j i = 2 * (m + b) by linarith] at h3
  rw [← ha, ← hb]
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  by_contra hlt
  push Not at hlt
  have h4 : 4*m + (a+b) ≤ 1 := by nlinarith
  have h5 : (a+b) * (4*m + (a+b)) ≤ a+b := mul_le_of_le_one_right (by linarith) h4
  nlinarith [sq_nonneg (a-b)]

theorem small {i j : ι} (hM : M i j ≤ 1/8) : M i j ≤ 2 * defect w M i j := by
  nlinarith [h.mul_le_defect (hM.trans (by norm_num)), h.nonneg i j]

theorem big {i j : ι} (hM : 1/8 ≤ M i j) : 1/4 - M i j ≤ 2 * defect w M i j := by
  rcases le_total (M i j) (1/4) with h1 | h1
  · nlinarith [h.mul_le_defect h1]
  · linarith [h.defect_nonneg i j]

theorem sum_M_add (i : ι) : ∑ j, (M i j + (w i j / 2 - M i j)) = 1/2 := by
  simp only [add_sub_cancel, ← sum_div, h.sum_eq]

theorem sum_M_le (i : ι) (S : Finset ι) : ∑ j ∈ S, M i j ≤ 1/2 := by
  have h1 := h.sum_w_le i S
  have h2 := sum_le_sum fun j (_ : j ∈ S) => h.le_half i j
  rw [← sum_div] at h2
  linarith

theorem le_sum_M (i : ι) : 1/2 - total w M i ≤ ∑ j, M i j := by
  have h1 := h.sum_M_add i
  rw [sum_add_distrib] at h1
  have h2 : ∑ j, (w i j / 2 - M i j) ≤ total w M i := sum_le_sum fun j _ => by
    unfold defect
    linarith [h.le_half j i]
  linarith

/-! ## Heavy pairs -/

theorem heavy_unique {i j k : ι} (hj : 5/16 < M i j) (hk : 5/16 < M i k) :
    j = k := by
  by_contra hjk
  linarith [h.w_add_le i hjk, h.le_half i j, h.le_half i k]

/-- Inequality (7). -/
theorem heavy_other {i j l : ι} (hj : 5/16 < M i j) (hl : l ≠ j) : M i l ≤ 4 * defect w M i l := by
  have h1 : M i l ≤ 3/16 := by linarith [h.w_add_le i hl, h.le_half i j, h.le_half i l]
  nlinarith [h.mul_le_defect (h1.trans (by norm_num)), h.nonneg i l]

theorem heavy_le {i j : ι} (hj : 5/16 < M i j) : 1/2 - M i j ≤ 5 * total w M i := by
  have h1 := h.sum_M_add i
  rw [← add_sum_erase _ _ (mem_univ j)] at h1
  have h2 : ∑ l ∈ univ.erase j, (M i l + (w i l / 2 - M i l)) ≤
      ∑ l ∈ univ.erase j, 5 * defect w M i l := sum_le_sum fun l hl => by
    have h3 := h.heavy_other hj (ne_of_mem_erase hl)
    have h4 : w i l / 2 - M i l ≤ defect w M i l := by
      unfold defect
      linarith [h.le_half l i]
    linarith
  have h5 : w i j / 2 - M i j ≤ 5 * defect w M i j := by
    unfold defect
    linarith [h.le_half j i, h.le_half i j]
  have h6 : 5 * defect w M i j + ∑ l ∈ univ.erase j, 5 * defect w M i l = 5 * total w M i := by
    rw [add_sum_erase _ (fun l => 5 * defect w M i l) (mem_univ j), total, mul_sum]
  linarith

/-! ## Good rows -/

/-- A good row has exactly two edges. -/
theorem two_big {i : ι} (hi : Good w M i) :
    ∃ j k, j ≠ k ∧ 1/8 < M i j ∧ 1/8 < M i k ∧ ∀ l, 1/8 < M i l → l = j ∨ l = k := by
  obtain ⟨h1, h2⟩ := hi
  simp only [Heavy, not_exists, not_lt] at h1
  let B := univ.filter fun j => 1/8 < M i j
  have hB : ∀ j, j ∈ B ↔ 1/8 < M i j := fun j => by simp [B]
  have h3 : B.card = 2 := by
    refine le_antisymm (not_lt.mp fun h3 => ?_) (Nat.succ_le_iff.mpr (not_le.mp fun h3 => ?_))
    · obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (Nat.succ_le_iff.mpr h3)
      have h4 := sum_le_sum fun j (hj : j ∈ S) => h.big ((hB j).mp (hS hj)).le
      rw [sum_sub_distrib, sum_const, hS3, ← mul_sum, nsmul_eq_mul] at h4
      have h5 := h.sum_M_le i S
      have h6 := h.sum_defect_le i S
      norm_num at h4
      linarith
    · have h4 : ∑ j, M i j ≤ ∑ j, (2 * defect w M i j + if j ∈ B then 5/16 else 0) := by
        refine sum_le_sum fun j _ => ?_
        have h5 := h.defect_nonneg i j
        split_ifs with hj
        · linarith [h1 j]
        · linarith [h.small (not_lt.mp fun h6 => hj ((hB j).mpr h6))]
      rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h4
      have h5 : (B.card : ℝ) ≤ 1 := by exact_mod_cast h3
      have h6 := h.le_sum_M i
      unfold total at h2 h6
      linarith
  obtain ⟨j, k, hjk, h4⟩ := card_eq_two.mp h3
  have h5 : ∀ l, 1/8 < M i l ↔ l = j ∨ l = k := fun l => by rw [← hB, h4]; simp
  exact ⟨j, k, hjk, (h5 j).mpr (.inl rfl), (h5 k).mpr (.inr rfl), fun l => (h5 l).mp⟩

/-- One of the two edges at a good row. -/
theorem edge_le {k : ι → ι → ℝ} (hk0 : ∀ i j, 0 ≤ k i j)
    (hk : ∀ i j, Good w M i → Good w M j → 1/8 < M i j →
      M i j - max (w i j / 2 - 1/4) 0 - max (w j i / 2 - 1/4) 0 ≤ k i j)
    {i j l : ι} (hi : Good w M i) (hjl : j ≠ l) (hj : 1/8 < M i j) (hl : 1/8 < M i l) :
    1/4 - k i j ≤ 8 * defect w M i j + 2 * defect w M i l +
      if ¬ Heavy M j ∧ ¬ Good w M j then 1/4 else 0 := by
  have hd := h.defect_nonneg i j
  have hd' := h.defect_nonneg i l
  have h0 := hk0 i j
  by_cases h1 : Heavy M j
  · obtain ⟨m, hm⟩ := h1
    have hne : i ≠ m := by
      rintro rfl
      exact hi.1 ⟨j, by rwa [h.symm i j]⟩
    have h2 := h.heavy_other hm hne
    have h3 : defect w M j i = defect w M i j := add_comm _ _
    rw [← h.symm i j, h3] at h2
    have h4 : (0:ℝ) ≤ if ¬ Heavy M j ∧ ¬ Good w M j then 1/4 else 0 := by split_ifs <;> norm_num
    linarith
  by_cases h2 : Good w M j
  · rw [ite_eq_right fun h3 => h3.2 h2]
    have h3 := hk i j hi h2 hj
    have h4 := h.big hj.le
    have h5 := h.big hl.le
    have h6 := h.w_add_le i hjl
    have h7 := h.le_half i j
    have h8 := h.le_half j i
    have h9 := h.le_half i l
    have h10 : defect w M i j = (w i j / 2 - M i j) + (w j i / 2 - M i j) := by
      rw [defect, h.symm j i]
    rw [← h.symm i j] at h8
    rcases le_total (M i j) (1/4) with h11 | h11
    · have h12 : max (w i j / 2 - 1/4) 0 ≤ w i j / 2 - M i j := max_le (by linarith) (by linarith)
      have h13 : max (w j i / 2 - 1/4) 0 ≤ w j i / 2 - M i j := max_le (by linarith) (by linarith)
      linarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h3
      linarith
  · rw [ite_eq_left ⟨h1, h2⟩]
    linarith

/-- A row that is neither heavy nor good pays for itself and for its edges. -/
theorem bad_le {i : ι} (h1 : ¬ Heavy M i) (h2 : ¬ Good w M i) :
    1/2 + ∑ j, (if 1/8 < M i j then (1/4:ℝ) else 0) ≤ 16 * total w M i := by
  have h3 : 1/16 ≤ total w M i := not_lt.mp fun h3 => h2 ⟨h1, h3⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  let B := univ.filter fun j => 1/8 < M i j
  have hB : ∀ j ∈ B, 1/8 < M i j := fun j hj => (mem_filter.mp hj).2
  change 1/2 + (B.card : ℝ) * (1/4) ≤ _
  rcases Nat.lt_or_ge 2 B.card with h4 | h4
  · have h5 := sum_le_sum fun j (hj : j ∈ B) => (hB j hj).le
    have h6 := h.sum_M_le i B
    rw [sum_const, nsmul_eq_mul] at h5
    have h7 : B.card ≤ 4 := by
      have : (B.card : ℝ) ≤ 4 := by linarith
      exact_mod_cast this
    have h8 : ∀ j ∈ B, 1/2 * (1/4 - M i j) ≤ defect w M i j := fun j hj => by
      linarith [h.big (hB j hj).le]
    have h9 := (sum_le_sum h8).trans (h.sum_defect_le i B)
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at h9
    have h10 : (3:ℝ) ≤ B.card := by exact_mod_cast h4
    rcases Nat.lt_or_ge B.card 4 with h11 | h11
    · have h12 : (B.card : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ h11
      linarith
    · have h12 : (4:ℝ) ≤ B.card := by exact_mod_cast h11
      have h13 : (B.card : ℝ) ≤ 4 := by exact_mod_cast h7
      linarith
  · have h5 : (B.card : ℝ) ≤ 2 := by exact_mod_cast h4
    linarith

/-- If `k` keeps the heavy pairs and, up to the parts outside the halves, the edges between good
rows, it keeps nearly the whole weight. -/
theorem kept_bound {k : ι → ι → ℝ} (hk0 : ∀ i j, 0 ≤ k i j)
    (hk1 : ∀ i j, 5/16 < M i j → M i j ≤ k i j)
    (hk : ∀ i j, Good w M i → Good w M j → 1/8 < M i j →
      M i j - max (w i j / 2 - 1/4) 0 - max (w j i / 2 - 1/4) 0 ≤ k i j) :
    ∑ i, (1/2 - ∑ j, k i j) ≤ 16 * ∑ i, total w M i := by
  let bad := fun i => ¬ Heavy M i ∧ ¬ Good w M i
  let e := fun i j => if bad j ∧ 1/8 < M i j then (1/4:ℝ) else 0
  have he : ∀ i j, 0 ≤ e i j := fun i j => by simp only [e]; split_ifs <;> norm_num
  have h1 : ∀ i, 1/2 - ∑ j, k i j ≤
      (if bad i then 1/2 else 10 * total w M i) + ∑ j, e i j := by
    intro i
    have h2 : 0 ≤ ∑ j, e i j := sum_nonneg fun j _ => he i j
    have h3 := h.total_nonneg i
    by_cases hb : bad i
    · rw [ite_eq_left hb]
      linarith [sum_nonneg fun j (_ : j ∈ univ) => hk0 i j]
    rw [ite_eq_right hb]
    by_cases h4 : Heavy M i
    · obtain ⟨j, hj⟩ := h4
      linarith [h.heavy_le hj, hk1 i j hj, single_le_sum (fun j _ => hk0 i j) (mem_univ j)]
    have hg : Good w M i := not_not.mp fun h5 => hb ⟨h4, h5⟩
    obtain ⟨j, l, hjl, hj, hl, -⟩ := h.two_big hg
    have h5 := h.edge_le hk0 hk hg hjl hj hl
    have h6 := h.edge_le hk0 hk hg hjl.symm hl hj
    have h7 : k i j + k i l ≤ ∑ j, k i j := by
      rw [← sum_pair hjl]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hk0 i j
    have h8 : e i j + e i l ≤ ∑ j, e i j := by
      rw [← sum_pair hjl]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => he i j
    have h9 := h.defect_add_le i hjl
    simp only [e, bad, hj, hl, and_true] at h8
    simp only [e, bad]
    linarith
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, sum_comm, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hb : bad i
  · simp only [e, hb, true_and, ite_true, fun j => h.symm j i]
    exact h.bad_le hb.1 hb.2
  · simp only [e, hb, false_and, ite_false, sum_const_zero]
    linarith [h.total_nonneg i]

end Main

end ClearSets.PairsRings
