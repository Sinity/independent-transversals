module

public import ClearRows.Light.Merge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights at a corner

An average of values is linear in the weights of one row. So these weights can be moved to at most
two other rows, with the weight `1` on the first one if possible.

* `exists_corner`: all rows are moved to a corner.
-/

@[expose] public section

namespace ClearRows.Light

open Finset

variable {I : Type*} [DecidableEq I]

/-- The weights of a row at a corner: as much as possible on `m`, and the rest on `n`. -/
noncomputable def corner (r : ℝ) (m n j : I) : ℝ :=
  if j = m then min r 1 else if j = n then max (r - 1) 0 else 0

/-- The weights of the row `i` are at a corner. -/
def AtCorner (T : I → ℝ) (W : I → I → ℝ) (s : Finset I) (i : I) : Prop :=
  (s.erase i).Nonempty → ∃ m ∈ s.erase i, ∃ n, ∀ j ∈ s.erase i, W i j = corner (2 - T i) m n j

/-- The largest value of a linear function of weights that are at most `1`. -/
lemma exists_corner_row {t : Finset I} (ht : t.Nonempty) {v D : I → ℝ} {r : ℝ}
    (v0 : ∀ j ∈ t, 0 ≤ v j) (v1 : ∀ j ∈ t, v j ≤ 1) (D0 : ∀ j ∈ t, 0 ≤ D j)
    (hv : ∑ j ∈ t, v j ≤ r) :
    ∃ m ∈ t, ∃ n, ∑ j ∈ t, v j * D j ≤ ∑ j ∈ t, corner r m n j * D j := by
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image D ht
  refine ⟨m, hm, ?_⟩
  rcases le_total r 1 with hr | hr
  · refine ⟨m, ?_⟩
    have e : ∑ j ∈ t, corner r m m j * D j = r * D m := by
      rw [sum_eq_single m (fun j _ hj ↦ by simp [corner, hj]) fun h ↦ absurd hm h]
      simp [corner, hr]
    rw [e]
    calc ∑ j ∈ t, v j * D j ≤ ∑ j ∈ t, v j * D m :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmax j hj) (v0 j hj)
      _ ≤ r * D m := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hv (D0 m hm)
  have vm := v1 m hm
  have Dm := D0 m hm
  rw [← add_sum_erase _ _ hm] at hv
  rcases (t.erase m).eq_empty_or_nonempty with ht' | ht'
  · refine ⟨m, ?_⟩
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, ht', sum_empty, sum_empty]
    simp only [corner, ite_true, min_eq_right hr]
    nlinarith
  obtain ⟨n, hn, hmax'⟩ := (t.erase m).exists_max_image D ht'
  refine ⟨n, ?_⟩
  have hnm := ne_of_mem_erase hn
  have e : ∑ j ∈ t.erase m, corner r m n j * D j = (r - 1) * D n := by
    rw [sum_eq_single n (fun j hj hjn ↦ by simp [corner, hjn, ne_of_mem_erase hj])
      fun h ↦ absurd hn h]
    simp [corner, hnm, hr]
  have h1 : ∑ j ∈ t.erase m, v j * D j ≤ (r - v m) * D n := by
    calc ∑ j ∈ t.erase m, v j * D j ≤ ∑ j ∈ t.erase m, v j * D n :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmax' j hj) (v0 j (mem_of_mem_erase hj))
      _ ≤ (r - v m) * D n := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (D0 n (mem_of_mem_erase hn))
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, e]
  simp only [corner, ite_true, min_eq_right hr]
  nlinarith [mul_nonneg (sub_nonneg.mpr vm) (sub_nonneg.mpr (hmax n (mem_of_mem_erase hn)))]

lemma corner_nonneg {r : ℝ} (r0 : 0 ≤ r) (m n j : I) : 0 ≤ corner r m n j := by
  unfold corner
  split_ifs
  exacts [le_min r0 zero_le_one, le_max_right _ _, le_rfl]

lemma corner_le_one {r : ℝ} (r2 : r ≤ 2) (m n j : I) : corner r m n j ≤ 1 := by
  unfold corner
  split_ifs
  exacts [min_le_right _ _, max_le (by linarith) zero_le_one, zero_le_one]

lemma sum_corner_le {r : ℝ} (r0 : 0 ≤ r) (m n : I) (t : Finset I) :
    ∑ j ∈ t, corner r m n j ≤ r := by
  have h1 := le_min r0 zero_le_one
  have h2 := le_max_right (r - 1) 0
  have h3 (j : I) : corner r m n j ≤ (if j = m then min r 1 else 0) +
      if j = n then max (r - 1) 0 else 0 := by
    unfold corner
    split_ifs <;> linarith
  refine (sum_le_sum fun j _ ↦ h3 j).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  have h4 : min r 1 + max (r - 1) 0 = r := by
    rcases le_total r 1 with hr | hr
    · rw [min_eq_left hr, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right hr, max_eq_left (by linarith)]
      ring
  split_ifs <;> linarith

variable {T : I → ℝ} {W l : I → I → ℝ} {s : Finset I} {Ω : Type*} [Fintype Ω] {g : Ω → ℝ}
  {δ : Ω → I → ℝ}

/-- The weights of one row are moved to a corner. -/
lemma exists_corner_step (hg : ∀ ω, 0 ≤ g ω) (h0 : ∀ ω, ∀ i ∈ s, 0 ≤ δ ω i)
    (h1 : ∀ ω, ∀ i ∈ s, δ ω i ≤ T i) (T0 : ∀ i ∈ s, 0 ≤ T i) (h : Frame T W l s) {i : I}
    (hi : i ∈ s) (hs : (s.erase i).Nonempty) :
    ∃ W' l', Frame T W' l' s ∧ AtCorner T W' s i ∧ (∀ j, j ≠ i → W' j = W j) ∧
      ∑ ω, g ω * val (δ ω) l' s ≤ ∑ ω, g ω * val (δ ω) l s := by
  have r0 : 0 ≤ 2 - T i := by
    have h2 := h.sum_le i hi
    have h3 := sum_nonneg fun j hj ↦
      h.weight_nonneg i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    linarith
  have r2 : 2 - T i ≤ 2 := by linarith [T0 i hi]
  let N (j : I) : ℝ := ∑ ω, g ω * val (δ ω) l ((s.erase i).erase j)
  have N0 (j : I) : 0 ≤ N j := sum_nonneg fun ω _ ↦ mul_nonneg (hg ω)
    ((h.system (h0 ω) (h1 ω)).mono ((erase_subset j _).trans (erase_subset i s))).val_nonneg
  have mem {j : I} (hj : j ∈ s.erase i) : j ∈ s ∧ i ≠ j :=
    ⟨mem_of_mem_erase hj, (ne_of_mem_erase hj).symm⟩
  obtain ⟨m, hm, n, hmn⟩ := exists_corner_row hs (v := W i) (D := fun j ↦ W j i * N j)
    (r := 2 - T i) (fun j hj ↦ h.weight_nonneg i hi j (mem hj).1 (mem hj).2)
    (fun j hj ↦ h.weight_le i hi j (mem hj).1 (mem hj).2)
    (fun j hj ↦ mul_nonneg (h.weight_nonneg j (mem hj).1 i hi (mem hj).2.symm) (N0 j))
    (by linarith [h.sum_le i hi])
  let c : I → ℝ := corner (2 - T i) m n
  have c0 : ∀ j, 0 ≤ c j := corner_nonneg r0 m n
  let W' (j : I) : I → ℝ := if j = i then c else W j
  let l' (j k : I) : ℝ := if j = i then c k * W k i else if k = i then c j * W j i else l j k
  have symm (j k : I) : l' j k = l' k j := by
    simp only [l']
    split_ifs with h2 h3 h3
    exacts [by rw [h2, h3], rfl, rfl, h.symm j k]
  have row : W' i = c := ite_eq_left rfl
  have other {j : I} (hj : j ≠ i) : W' j = W j := ite_eq_right hj
  have lrow (j : I) : l' i j = c j * W j i := ite_eq_left rfl
  have lother {j k : I} (hj : j ≠ i) (hk : k ≠ i) : l' j k = l j k := by
    simp only [l', hj, hk, ite_false]
  refine ⟨W', l', ⟨symm, fun j hj k hk hjk ↦ ?_, fun j hj k hk hjk ↦ ?_, fun j hj k hk hjk ↦ ?_,
    fun j hj k hk hjk ↦ ?_, fun j hj ↦ ?_⟩, fun _ ↦ ⟨m, hm, n, fun j _ ↦ by rw [row]⟩,
      fun j hj ↦ other hj, ?_⟩
  · by_cases e : j = i
    · rw [e, row]
      exact c0 k
    · rw [other e]
      exact h.weight_nonneg j hj k hk hjk
  · by_cases e : j = i
    · rw [e, row]
      exact corner_le_one r2 m n k
    · rw [other e]
      exact h.weight_le j hj k hk hjk
  · by_cases e : j = i
    · subst e
      rw [lrow]
      exact mul_nonneg (c0 k) (h.weight_nonneg k hk j hj hjk.symm)
    · by_cases e' : k = i
      · subst e'
        rw [symm, lrow]
        exact mul_nonneg (c0 j) (h.weight_nonneg j hj k hk hjk)
      · rw [lother e e']
        exact h.nonneg j hj k hk hjk
  · by_cases e : j = i
    · subst e
      rw [lrow, row, other hjk.symm]
    · by_cases e' : k = i
      · subst e'
        rw [symm, lrow, row, other e, mul_comm]
      · rw [lother e e', other e, other e']
        exact h.le_mul j hj k hk hjk
  · by_cases e : j = i
    · rw [e, row]
      linarith [sum_corner_le r0 m n (s.erase i)]
    · rw [other e]
      exact h.sum_le j hj
  · have e (L : I → I → ℝ) (hL : ∀ j k, L j k = L k j)
        (same : ∀ j k, j ≠ i → k ≠ i → L j k = l j k) : ∑ ω, g ω * val (δ ω) L s =
          ∑ ω, g ω * ((2 - δ ω i) * val (δ ω) l (s.erase i)) -
            ∑ j ∈ s.erase i, L i j * N j := by
      have e2 (ω : Ω) (t : Finset I) (ht : t ⊆ s.erase i) : val (δ ω) L t = val (δ ω) l t :=
        val_congr hL h.symm (fun _ _ ↦ rfl) fun j hj k hk _ ↦
          same j k (ne_of_mem_erase (ht hj)) (ne_of_mem_erase (ht hk))
      simp only [N, mul_sum]
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [val_eq hL hi, expand, e2 ω _ subset_rfl, mul_sub, mul_sum]
      refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
      rw [e2 ω _ (erase_subset j _)]
      ring
    rw [e l' symm fun j k ↦ lother, e l h.symm fun _ _ _ _ ↦ rfl]
    refine sub_le_sub_left ((sum_le_sum fun j hj ↦ ?_).trans (hmn.trans_eq
      (sum_congr rfl fun j _ ↦ by rw [lrow, mul_assoc]))) _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.le_mul i hi j (mem hj).1 (mem hj).2) (N0 j)

/-- **All rows are moved to a corner.** -/
theorem exists_corner (hg : ∀ ω, 0 ≤ g ω) (h0 : ∀ ω, ∀ i ∈ s, 0 ≤ δ ω i)
    (h1 : ∀ ω, ∀ i ∈ s, δ ω i ≤ T i) (T0 : ∀ i ∈ s, 0 ≤ T i) (h : Frame T W l s) :
    ∃ W' l', Frame T W' l' s ∧ (∀ i ∈ s, AtCorner T W' s i) ∧
      ∑ ω, g ω * val (δ ω) l' s ≤ ∑ ω, g ω * val (δ ω) l s := by
  have key (t : Finset I) (ht : t ⊆ s) : ∃ W' l', Frame T W' l' s ∧
      (∀ i ∈ t, AtCorner T W' s i) ∧
        ∑ ω, g ω * val (δ ω) l' s ≤ ∑ ω, g ω * val (δ ω) l s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨W, l, h, by simp, le_rfl⟩
    | insert i t hit ih =>
      obtain ⟨W₁, l₁, h2, h3, h4⟩ := ih ((subset_insert i t).trans ht)
      have hi := ht (mem_insert_self i t)
      rcases (s.erase i).eq_empty_or_nonempty with hs | hs
      · refine ⟨W₁, l₁, h2, fun j hj ↦ ?_, h4⟩
        rcases mem_insert.mp hj with rfl | hj
        exacts [fun h ↦ absurd hs h.ne_empty, h3 j hj]
      obtain ⟨W₂, l₂, h5, h6, h7, h8⟩ := exists_corner_step hg h0 h1 T0 h2 hi hs
      refine ⟨W₂, l₂, h5, fun j hj ↦ ?_, h8.trans h4⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact h6
      · rw [AtCorner, h7 j (ne_of_mem_of_not_mem hj hit)]
        exact h3 j hj
  exact key s subset_rfl

end ClearRows.Light
