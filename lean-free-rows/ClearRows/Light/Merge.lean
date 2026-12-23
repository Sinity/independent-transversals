module

public import ClearRows.Systems.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merging two rows

The row `b` has the weight `1` on the row `a`. It is merged into the row `a`, with the factor
`W a b`.

* `val_fold_le`: this does not increase the value.
* `Frame.fold`: the conditions stay, if the new weights are at most `1`.
-/

@[expose] public section

namespace ClearRows.Light

open Finset

variable {I : Type*} [DecidableEq I]

/-- The numbers `v` after `b` is merged into `a`. -/
def fold (a b : I) (w : ℝ) (v : I → ℝ) (i : I) : ℝ := if i = a then v a + w * v b else v i

/-- The numbers of the pairs after `b` is merged into `a`. -/
def foldLink (a b : I) (w : ℝ) (l : I → I → ℝ) (i j : I) : ℝ :=
  if i = a then l a j + w * l b j else if j = a then l a i + w * l b i else l i j

/-- The weights after `b` is merged into `a`. -/
noncomputable def foldWeight (a b : I) (W : I → I → ℝ) (i j : I) : ℝ :=
  if i = a then (if W j a = 0 then 0 else W a j) + if W j b = 0 then 0 else W a b * W b j
  else if j = a then max (W i a) (W i b) else W i j

variable {d T : I → ℝ} {W l : I → I → ℝ} {s : Finset I} {a b : I}

lemma foldLink_symm (hl : ∀ i j, l i j = l j i) (w : ℝ) (i j : I) :
    foldLink a b w l i j = foldLink a b w l j i := by
  unfold foldLink
  split_ifs with h1 h2 h2
  exacts [by rw [h1, h2], rfl, rfl, hl i j]

/-- A row is removed, and its weights are added to the numbers `d`. -/
lemma _root_.ClearRows.System.add (h : System d W l s) (hb : b ∈ s) {z : I → ℝ}
    (hz : ∀ i ∈ s.erase b, 0 ≤ z i ∧ z i ≤ W i b) :
    System (fun i ↦ d i + z i) W l (s.erase b) := by
  have h2 := h.mono (erase_subset b s)
  refine ⟨h.symm, fun i hi ↦ add_nonneg (h2.d_nonneg i hi) (hz i hi).1, h2.weight_nonneg,
    h2.nonneg, h2.le_mul, h2.le_weight, fun i hi ↦ ?_⟩
  have h3 := h.sum_le i (mem_of_mem_erase hi)
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(ne_of_mem_erase hi).symm, hb⟩), erase_right_comm] at h3
  linarith [(hz i hi).2]

/-- **Merging two rows does not increase the value.** -/
theorem val_fold_le (h : System d W l s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (one : W b a = 1) :
    val (fold a b (W a b) d) (foldLink a b (W a b) l) (s.erase b) ≤ val d l s := by
  have ha' : a ∈ s.erase b := mem_erase.mpr ⟨hab, ha⟩
  have w0 := h.weight_nonneg a ha b hb hab
  obtain ⟨w, hw⟩ : ∃ w, w = W a b := ⟨_, rfl⟩
  rw [← hw] at w0 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = (s.erase b).erase a := ⟨_, rfl⟩
  have same (t : Finset I) (ht : a ∉ t) : val (fold a b w d) (foldLink a b w l) t = val d l t :=
    val_congr (foldLink_symm h.symm w) h.symm
      (fun i hi ↦ ite_eq_right (ne_of_mem_of_not_mem hi ht)) fun i hi j hj _ ↦ by
        rw [foldLink, ite_eq_right (ne_of_mem_of_not_mem hi ht),
          ite_eq_right (ne_of_mem_of_not_mem hj ht)]
  have har : a ∉ r := hr ▸ notMem_erase a _
  have new : val (fold a b w d) (foldLink a b w l) (s.erase b) = val d l (s.erase b) -
      w * d b * val d l r - w * ∑ k ∈ r, l b k * val d l (r.erase k) := by
    rw [val_eq (foldLink_symm h.symm w) ha', val_eq h.symm ha', expand, expand, ← hr, same r har,
      sum_congr rfl fun k _ ↦ by rw [same _ fun h ↦ har (mem_of_mem_erase h)]]
    simp only [fold, foldLink, ite_true, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    ring
  have old : val d l s = (2 - d b) * val d l (s.erase b) - l b a * val d l r -
      ∑ k ∈ r, l b k * val d l ((s.erase b).erase k) := by
    rw [val_eq h.symm hb, expand, ← add_sum_erase _ _ ha', ← hr]
    ring
  have mem {k : I} (hk : k ∈ r) : k ∈ s ∧ k ≠ b ∧ k ≠ a := by
    rw [hr] at hk
    exact ⟨mem_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase (mem_of_mem_erase hk),
      ne_of_mem_erase hk⟩
  -- The values with `w` added to `d a`.
  have A0 : 0 ≤ val d l (s.erase b) - w * val d l r := by
    rw [hr, ← val_raise h.symm ha']
    refine (h.add hb (z := fun i ↦ if i = a then w else 0) fun i hi ↦ ?_).val_nonneg
    split_ifs with e
    · rw [e, hw]
      exact ⟨hw ▸ w0, le_rfl⟩
    · exact ⟨le_rfl, h.weight_nonneg i (mem_of_mem_erase hi) b hb (ne_of_mem_erase hi)⟩
  have step (k : I) (hk : k ∈ r) :
      l b k * (val d l ((s.erase b).erase k) - w * val d l (r.erase k)) ≤
        W b k * (val d l (s.erase b) - w * val d l r) := by
    obtain ⟨hks, hkb, hka⟩ := mem hk
    have hk' : k ∈ s.erase b := mem_erase.mpr ⟨hkb, hks⟩
    have h1 : 0 ≤ val (raise (raise d a w) k (W k b)) l (s.erase b) := by
      have h2 := h.add hb (z := fun i ↦ (if i = a then w else 0) + if i = k then W k b else 0)
        fun i hi ↦ by
          have h3 := h.weight_nonneg i (mem_of_mem_erase hi) b hb (ne_of_mem_erase hi)
          by_cases e : i = a
          · subst e
            simp [hka.symm, hw, h3]
          · by_cases e' : i = k
            · subst e'
              simp [e, h3]
            · simp [e, e', h3]
      have e : raise (raise d a w) k (W k b) =
          fun i ↦ d i + ((if i = a then w else 0) + if i = k then W k b else 0) :=
        funext fun i ↦ add_assoc _ _ _
      exact e ▸ h2.val_nonneg
    have hak : a ∈ (s.erase b).erase k := mem_erase.mpr ⟨hka.symm, ha'⟩
    rw [val_raise h.symm hk', val_raise h.symm ha', val_raise h.symm hak, erase_right_comm (a := k),
      ← hr] at h1
    have h2 : 0 ≤ val d l ((s.erase b).erase k) - w * val d l (r.erase k) := by
      rw [hr, erase_right_comm (a := a), ← val_raise h.symm hak]
      refine ((h.add hb (z := fun i ↦ if i = a then w else 0) fun i hi ↦ ?_).mono
        (erase_subset k _)).val_nonneg
      split_ifs with e
      · rw [e, hw]
        exact ⟨hw ▸ w0, le_rfl⟩
      · exact ⟨le_rfl, h.weight_nonneg i (mem_of_mem_erase hi) b hb (ne_of_mem_erase hi)⟩
    have h3 := mul_le_mul_of_nonneg_right (h.le_mul b hb k hks hkb.symm) h2
    have h4 := mul_nonneg (h.weight_nonneg b hb k hks hkb.symm) h1
    linarith
  have h1 := sum_le_sum step
  rw [← sum_mul] at h1
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ w, ← mul_sum] at h1
  have h2 := h.sum_le b hb
  rw [← add_sum_erase _ _ ha', ← hr, one] at h2
  have h3 := mul_nonneg (by linarith : 0 ≤ 1 - d b - ∑ k ∈ r, W b k) A0
  have h4 := h.le_mul b hb a ha hab.symm
  rw [one, one_mul, ← hw] at h4
  have h5 := mul_nonneg (sub_nonneg.mpr h4)
    (h.mono (hr ▸ (erase_subset a _).trans (erase_subset b s) : r ⊆ s)).val_nonneg
  rw [new, old]
  linarith

/-- The conditions for the weights: all weights are at most `1`, and `T i` is the largest value of
`d i`. -/
structure Frame (T : I → ℝ) (W l : I → I → ℝ) (s : Finset I) : Prop where
  symm : ∀ i j, l i j = l j i
  weight_nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ W i j
  weight_le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W i j ≤ 1
  nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ l i j
  le_mul : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ W i j * W j i
  sum_le : ∀ i ∈ s, T i + ∑ j ∈ s.erase i, W i j ≤ 2

lemma Frame.system (h : Frame T W l s) (h0 : ∀ i ∈ s, 0 ≤ d i) (h1 : ∀ i ∈ s, d i ≤ T i) :
    System d W l s :=
  ⟨h.symm, h0, h.weight_nonneg, h.nonneg, h.le_mul, fun i hi j hj hij ↦
    (h.le_mul i hi j hj hij).trans (mul_le_of_le_one_right (h.weight_nonneg i hi j hj hij)
      (h.weight_le j hj i hi hij.symm)),
    fun i hi ↦ (add_le_add_left (h1 i hi) _).trans (h.sum_le i hi)⟩

/-- The new numbers of the pairs are bounded by the new weights. -/
lemma Frame.fold_le_mul (h : Frame T W l s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {j : I}
    (hj : j ∈ s) (hja : j ≠ a) (hjb : j ≠ b) :
    l a j + W a b * l b j ≤ foldWeight a b W a j * max (W j a) (W j b) := by
  have w0 := h.weight_nonneg a ha b hb hab
  have h1 : l a j ≤ (if W j a = 0 then 0 else W a j) * max (W j a) (W j b) := by
    refine (h.le_mul a ha j hj hja.symm).trans ?_
    split_ifs with e
    · rw [e, mul_zero, zero_mul]
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.weight_nonneg a ha j hj hja.symm)
  have h2 : W a b * l b j ≤ (if W j b = 0 then 0 else W a b * W b j) * max (W j a) (W j b) := by
    refine (mul_le_mul_of_nonneg_left (h.le_mul b hb j hj hjb.symm) w0).trans ?_
    rw [← mul_assoc]
    split_ifs with e
    · rw [e, mul_zero, zero_mul]
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _)
        (mul_nonneg w0 (h.weight_nonneg b hb j hj hjb.symm))
  rw [foldWeight, ite_eq_left rfl, add_mul]
  exact add_le_add h1 h2

lemma Frame.foldWeight_le (h : Frame T W l s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {j : I}
    (hj : j ∈ s) (hja : j ≠ a) (hjb : j ≠ b) :
    0 ≤ foldWeight a b W a j ∧ foldWeight a b W a j ≤ W a j + W a b * W b j := by
  have h1 := h.weight_nonneg a ha j hj hja.symm
  have h2 := mul_nonneg (h.weight_nonneg a ha b hb hab) (h.weight_nonneg b hb j hj hjb.symm)
  rw [foldWeight, ite_eq_left rfl]
  constructor <;> split_ifs <;> linarith

/-- The new row `a` has a bounded sum. -/
lemma Frame.fold_sum_le (h : Frame T W l s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (one : W b a = 1) :
    fold a b (W a b) T a + ∑ j ∈ (s.erase b).erase a, (W a j + W a b * W b j) ≤ 2 := by
  have h1 := h.sum_le a ha
  have h2 := h.sum_le b hb
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, hb⟩), erase_right_comm] at h1
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hab, ha⟩), one] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (h.weight_nonneg a ha b hb hab)
  rw [fold, ite_eq_left rfl, sum_add_distrib, ← mul_sum]
  linarith

/-- The conditions stay when two rows are merged, if the new weights are at most `1`. -/
lemma Frame.fold (h : Frame T W l s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (one : W b a = 1)
    (le : ∀ j ∈ (s.erase b).erase a, foldWeight a b W a j ≤ 1) :
    Frame (fold a b (W a b) T) (foldWeight a b W) (foldLink a b (W a b) l) (s.erase b) := by
  have w0 := h.weight_nonneg a ha b hb hab
  have old {i j : I} (hi : i ≠ a) (hj : j ≠ a) : foldWeight a b W i j = W i j := by
    rw [foldWeight, ite_eq_right hi, ite_eq_right hj]
  have col {i : I} (hi : i ≠ a) : foldWeight a b W i a = max (W i a) (W i b) := by
    rw [foldWeight, ite_eq_right hi, ite_eq_left rfl]
  have link {i j : I} (hi : i ≠ a) (hj : j ≠ a) : foldLink a b (W a b) l i j = l i j := by
    rw [foldLink, ite_eq_right hi, ite_eq_right hj]
  have row (j : I) : foldLink a b (W a b) l a j = l a j + W a b * l b j := ite_eq_left rfl
  have sy := foldLink_symm (a := a) (b := b) h.symm (W a b)
  refine ⟨sy, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_,
    fun i hi j hj hij ↦ ?_, fun i hi ↦ ?_⟩
  all_goals obtain ⟨hib, his⟩ := mem_erase.mp hi
  · obtain ⟨hjb, hjs⟩ := mem_erase.mp hj
    by_cases hia : i = a
    · subst hia
      exact (h.foldWeight_le ha hb hab hjs hij.symm hjb).1
    · by_cases hja : j = a
      · subst hja
        rw [col hia]
        exact le_max_of_le_left (h.weight_nonneg i his j ha hia)
      · rw [old hia hja]
        exact h.weight_nonneg i his j hjs hij
  · obtain ⟨hjb, hjs⟩ := mem_erase.mp hj
    by_cases hia : i = a
    · subst hia
      exact le j (mem_erase.mpr ⟨hij.symm, hj⟩)
    · by_cases hja : j = a
      · subst hja
        rw [col hia]
        exact max_le (h.weight_le i his j ha hia) (h.weight_le i his b hb hib)
      · rw [old hia hja]
        exact h.weight_le i his j hjs hij
  · obtain ⟨hjb, hjs⟩ := mem_erase.mp hj
    have key {j : I} (hjs : j ∈ s) (hjb : j ≠ b) (hja : j ≠ a) :
        0 ≤ foldLink a b (W a b) l a j := by
      rw [row]
      exact add_nonneg (h.nonneg a ha j hjs hja.symm)
        (mul_nonneg w0 (h.nonneg b hb j hjs hjb.symm))
    by_cases hia : i = a
    · subst hia
      exact key hjs hjb hij.symm
    · by_cases hja : j = a
      · subst hja
        rw [sy]
        exact key his hib hia
      · rw [link hia hja]
        exact h.nonneg i his j hjs hij
  · obtain ⟨hjb, hjs⟩ := mem_erase.mp hj
    by_cases hia : i = a
    · subst hia
      rw [row, col hij.symm]
      exact h.fold_le_mul ha hb hab hjs hij.symm hjb
    · by_cases hja : j = a
      · subst hja
        rw [sy, row, col hia, mul_comm (max _ _)]
        exact h.fold_le_mul ha hb hab his hia hib
      · rw [link hia hja, old hia hja, old hja hia]
        exact h.le_mul i his j hjs hij
  · by_cases hia : i = a
    · subst hia
      refine le_trans (add_le_add_right (sum_le_sum fun j hj ↦ ?_) _) (h.fold_sum_le ha hb hab one)
      exact (h.foldWeight_le ha hb hab (mem_of_mem_erase (mem_of_mem_erase hj))
        (ne_of_mem_erase hj) (ne_of_mem_erase (mem_of_mem_erase hj))).2
    · have h1 := h.sum_le i his
      have hb' : b ∈ s.erase i := mem_erase.mpr ⟨hib.symm, hb⟩
      have ha' : a ∈ (s.erase i).erase b := mem_erase.mpr ⟨hab, mem_erase.mpr ⟨Ne.symm hia, ha⟩⟩
      rw [← add_sum_erase _ _ hb', ← add_sum_erase _ _ ha'] at h1
      rw [erase_right_comm, ← add_sum_erase _ _ ha', col hia, Light.fold, ite_eq_right hia,
        sum_congr rfl fun j hj ↦ old hia (ne_of_mem_erase hj)]
      have := max_le_add_of_nonneg (h.weight_nonneg i his a ha hia)
        (h.weight_nonneg i his b hb hib)
      linarith

end ClearRows.Light
