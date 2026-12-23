module

public import ClearRows.Light.Corner
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Merging three rows

If merging `b` into `a` gives a weight above `1` on a row `k`, then the three rows have no pairs
with the other rows, and all three rows can be merged.
-/

@[expose] public section

namespace ClearRows.Light

open Finset

variable {I : Type*} [DecidableEq I]

/-- The function `l`, with zeros in the row and in the column of `a`. -/
def cut (a : I) (l : I → I → ℝ) (i j : I) : ℝ := if i = a ∨ j = a then 0 else l i j

variable {T : I → ℝ} {W l : I → I → ℝ} {s : Finset I} {a b k : I}

/-- A row at a corner has at most two weights, and two weights only if `T i < 1`. -/
lemma AtCorner.two {i j z : I} (h : AtCorner T W s i) (hj : j ∈ s.erase i) (hz : z ∈ s.erase i)
    (hjz : j ≠ z) (h1 : W i j ≠ 0) (h2 : W i z ≠ 0) :
    T i < 1 ∧ ∀ x ∈ s.erase i, x ≠ j → x ≠ z → W i x = 0 := by
  obtain ⟨m, -, n, e⟩ := h ⟨j, hj⟩
  rw [e j hj] at h1
  rw [e z hz] at h2
  have key {x : I} (h3 : corner (2 - T i) m n x ≠ 0) : x = m ∨ x = n ∧ T i < 1 := by
    unfold corner at h3
    split_ifs at h3 with h4 h5
    · exact .inl h4
    · refine .inr ⟨h5, lt_of_not_ge fun h6 ↦ h3 (max_eq_right (by linarith))⟩
    · exact absurd rfl h3
  have h3 := key h1
  have h4 := key h2
  refine ⟨?_, fun x hx hxj hxz ↦ ?_⟩
  · rcases h3 with h3 | h3
    · rcases h4 with h4 | h4
      · exact absurd (h3.trans h4.symm) hjz
      · exact h4.2
    · exact h3.2
  · rw [e x hx]
    by_contra h5
    rcases key h5 with h5 | ⟨h5, -⟩ <;> rcases h3 with h3 | ⟨h3, -⟩ <;>
      rcases h4 with h4 | ⟨h4, -⟩ <;> simp_all

/-- The largest value of a bilinear function of two pairs of weights. -/
lemma cross_le {x y u v A B : ℝ} (x1 : x ≤ 1) (y1 : y ≤ 1) (u1 : u ≤ 1) (v1 : v ≤ 1) (u0 : 0 ≤ u)
    (v0 : 0 ≤ v) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h1 : x + y ≤ 2 - A) (h2 : u + v ≤ 2 - B) (hA : A ≤ 1)
    (hB : B ≤ 1) : x * u + y * v ≤ 1 + (1 - A) * (1 - B) := by
  rcases le_total x (1 - A) with h3 | h3
  · linarith [mul_nonneg x0 (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr x1)
      (sub_nonneg.mpr v1), mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr y1) v0]
  rcases le_total u (1 - B) with h4 | h4
  · linarith [mul_nonneg u0 (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr u1)
      (sub_nonneg.mpr y1), mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hA),
      mul_nonneg (sub_nonneg.mpr v1) y0]
  linarith [mul_le_mul (by linarith : y ≤ 2 - A - x) (by linarith : v ≤ 2 - B - u) v0
    (by linarith), mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr h4),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr u1)]

/-- **Three rows are merged.** -/
theorem triangle (h : Frame T W l s) (hc : ∀ i ∈ s, AtCorner T W s i) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (one : W b a = 1) (hk : k ∈ (s.erase b).erase a)
    (heavy : 1 < foldWeight a b W a k) :
    Frame (fold a k 1 (fold a b (W a b) T)) (cut a W) (cut a l) ((s.erase b).erase k) ∧
      ∀ d : I → ℝ, (∀ i ∈ s, 0 ≤ d i) → (∀ i ∈ s, d i ≤ T i) →
        val (fold a k 1 (fold a b (W a b) d)) (cut a l) ((s.erase b).erase k) ≤ val d l s := by
  obtain ⟨hka, hk'⟩ := mem_erase.mp hk
  obtain ⟨hkb, hks⟩ := mem_erase.mp hk'
  have w0 := h.weight_nonneg a ha b hb hab
  have w1 := h.weight_le a ha b hb hab
  have x0 := h.weight_nonneg a ha k hks hka.symm
  have x1 := h.weight_le a ha k hks hka.symm
  have z0 := h.weight_nonneg b hb k hks hkb.symm
  have z1 := h.weight_le b hb k hks hkb.symm
  have u0 := h.weight_nonneg k hks a ha hka
  have v0 := h.weight_nonneg k hks b hb hkb
  have y1 : W a b * W b k ≤ 1 := (mul_le_mul w1 z1 z0 zero_le_one).trans_eq (one_mul 1)
  have hu : W k a ≠ 0 := fun e ↦ by
    rw [foldWeight, ite_eq_left rfl, ite_eq_left e, zero_add] at heavy
    split_ifs at heavy <;> linarith
  have hv : W k b ≠ 0 := fun e ↦ by
    rw [foldWeight, ite_eq_left rfl, ite_eq_left e, add_zero] at heavy
    split_ifs at heavy <;> linarith
  rw [foldWeight, ite_eq_left rfl, ite_eq_right hu, ite_eq_right hv] at heavy
  have hx : W a k ≠ 0 := fun e ↦ by linarith
  have hy : W a b * W b k ≠ 0 := fun e ↦ by linarith
  have mem {i j : I} (hj : j ∈ s) (hij : j ≠ i) : j ∈ s.erase i := mem_erase.mpr ⟨hij, hj⟩
  obtain ⟨-, za⟩ := (hc a ha).two (mem hb hab.symm) (mem hks hka) hkb.symm (left_ne_zero_of_mul hy)
    hx
  obtain ⟨-, zb⟩ := (hc b hb).two (mem ha hab) (mem hks hkb) hka.symm (one ▸ one_ne_zero)
    (right_ne_zero_of_mul hy)
  obtain ⟨Tk, zk⟩ := (hc k hks).two (mem ha hka.symm) (mem hb hkb.symm) hab hu hv
  have zero {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (e : W i j = 0) : l i j = 0 :=
    le_antisymm ((h.le_mul i hi j hj hij).trans_eq (by rw [e, zero_mul])) (h.nonneg i hi j hj hij)
  have hsum := h.fold_sum_le ha hb hab one
  rw [← add_sum_erase _ _ hk] at hsum
  have hrest : 0 ≤ ∑ j ∈ ((s.erase b).erase a).erase k, (W a j + W a b * W b j) := by
    refine sum_nonneg fun j hj ↦ ?_
    have hj1 := mem_of_mem_erase hj
    have hj2 := mem_of_mem_erase hj1
    have hj3 := mem_of_mem_erase hj2
    exact add_nonneg (h.weight_nonneg a ha j hj3 (ne_of_mem_erase hj1).symm)
      (mul_nonneg w0 (h.weight_nonneg b hb j hj3 (ne_of_mem_erase hj2).symm))
  obtain ⟨A, hA⟩ : ∃ A, A = fold a b (W a b) T a := ⟨_, rfl⟩
  rw [← hA] at hsum
  have hkT : fold a b (W a b) T k = T k := ite_eq_right hka
  have sub : (s.erase b).erase k ⊆ s := (erase_subset k _).trans (erase_subset b s)
  constructor
  · refine ⟨fun i j ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_,
      fun i hi j hj hij ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [cut, or_comm (a := i = a), h.symm i j]
    · unfold cut
      split_ifs
      exacts [le_rfl, h.weight_nonneg i (sub hi) j (sub hj) hij]
    · unfold cut
      split_ifs
      exacts [zero_le_one, h.weight_le i (sub hi) j (sub hj) hij]
    · unfold cut
      split_ifs
      exacts [le_rfl, h.nonneg i (sub hi) j (sub hj) hij]
    · simp only [cut, or_comm (a := j = a)]
      split_ifs
      exacts [(mul_zero _).ge, h.le_mul i (sub hi) j (sub hj) hij]
    · by_cases hia : i = a
      · rw [sum_eq_zero fun j _ ↦ by rw [cut, ite_eq_left (.inl hia)], fold,
          ite_eq_left hia, ← hA, hkT]
        linarith
      · rw [fold, ite_eq_right hia, fold, ite_eq_right hia]
        refine le_trans (add_le_add_right ?_ _) (h.sum_le i (sub hi))
        refine (sum_le_sum fun j hj ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
          (erase_subset_erase i sub) fun j hj _ ↦
            h.weight_nonneg i (sub hi) j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
        unfold cut
        split_ifs
        exacts [h.weight_nonneg i (sub hi) j (sub (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm,
          le_rfl]
  · intro d d0 d1
    refine le_trans ?_ (val_fold_le (h.system d0 d1) ha hb hab one)
    have ha' : a ∈ s.erase b := mem ha hab
    have ha'' : a ∈ (s.erase b).erase k := mem_erase.mpr ⟨hka.symm, ha'⟩
    have csymm (i j : I) : cut a l i j = cut a l j i := by
      simp only [cut, or_comm (a := i = a), h.symm i j]
    have fsymm := foldLink_symm (a := a) (b := b) h.symm (W a b)
    obtain ⟨t, ht⟩ : ∃ t, t = ((s.erase b).erase a).erase k := ⟨_, rfl⟩
    have memt {j : I} (hj : j ∈ t) : j ∈ s ∧ j ≠ a ∧ j ≠ b ∧ j ≠ k := by
      rw [ht] at hj
      have hj1 := mem_of_mem_erase hj
      have hj2 := mem_of_mem_erase hj1
      exact ⟨mem_of_mem_erase hj2, ne_of_mem_erase hj1, ne_of_mem_erase hj2, ne_of_mem_erase hj⟩
    have la (j : I) (hj : j ∈ t) : foldLink a b (W a b) l a j = 0 := by
      obtain ⟨hjs, hja, hjb, hjk⟩ := memt hj
      rw [foldLink, ite_eq_left rfl, zero ha hjs hja.symm (za j (mem hjs hja) hjb hjk),
        zero hb hjs hjb.symm (zb j (mem hjs hjb) hja hjk), mul_zero, add_zero]
    have lk (j : I) (hj : j ∈ t) : foldLink a b (W a b) l k j = 0 := by
      obtain ⟨hjs, hja, hjb, hjk⟩ := memt hj
      rw [foldLink, ite_eq_right hka, ite_eq_right hja,
        zero hks hjs hjk.symm (zk j (mem hjs hjk) hja hjb)]
    have V1 : val (fold a b (W a b) d) (foldLink a b (W a b) l) t = val d l t :=
      val_congr fsymm h.symm (fun i hi ↦ ite_eq_right (memt hi).2.1) fun i hi j hj _ ↦ by
        rw [foldLink, ite_eq_right (memt hi).2.1, ite_eq_right (memt hj).2.1]
    have V2 : val (fold a k 1 (fold a b (W a b) d)) (cut a l) t = val d l t :=
      val_congr csymm h.symm (fun i hi ↦ by
        rw [fold, ite_eq_right (memt hi).2.1, fold, ite_eq_right (memt hi).2.1])
          fun i hi j hj _ ↦ ite_eq_right (not_or.mpr ⟨(memt hi).2.1, (memt hj).2.1⟩)
    have V0 : 0 ≤ val d l t := ((h.system d0 d1).mono fun j hj ↦ (memt hj).1).val_nonneg
    rw [val_eq csymm ha'', expand, erase_right_comm, ← ht, V2, sum_eq_zero fun j _ ↦ by
        rw [cut, ite_eq_left (.inl rfl), zero_mul],
      val_eq fsymm ha', expand, ← add_sum_erase _ _ hk, ← ht, V1, sum_eq_zero fun j hj ↦ by
        rw [la j hj, zero_mul], val_eq fsymm hk, expand, ← ht, V1, sum_eq_zero fun j hj ↦ by
        rw [lk j hj, zero_mul]]
    obtain ⟨D, hD⟩ : ∃ D, D = fold a b (W a b) d a := ⟨_, rfl⟩
    have hkd : fold a b (W a b) d k = d k := ite_eq_right hka
    have DA : D ≤ A := by
      rw [hD, hA, fold, fold, ite_eq_left rfl, ite_eq_left rfl]
      exact add_le_add (d1 a ha) (mul_le_mul_of_nonneg_left (d1 b hb) w0)
    rw [fold, ite_eq_left rfl, ← hD, hkd, one_mul, foldLink, ite_eq_left rfl]
    have L1 := h.le_mul a ha k hks hka.symm
    have L2 := mul_le_mul_of_nonneg_left (h.le_mul b hb k hks hkb.symm) w0
    have h1 := h.sum_le k hks
    rw [← add_sum_erase _ _ (mem ha hka.symm), ← add_sum_erase _ _ (mem_erase.mpr
      ⟨hab.symm, mem hb hkb.symm⟩)] at h1
    have h2 : 0 ≤ ∑ j ∈ ((s.erase k).erase a).erase b, W k j := sum_nonneg fun j hj ↦ by
      have hj' := mem_of_mem_erase (mem_of_mem_erase hj)
      exact h.weight_nonneg k hks j (mem_of_mem_erase hj') (ne_of_mem_erase hj').symm
    have L3 := cross_le x1 y1 (h.weight_le k hks a ha hka)
      (h.weight_le k hks b hb hkb) u0 v0 x0 (mul_nonneg w0 z0)
      (by linarith : W a k + W a b * W b k ≤ 2 - A) (by linarith : W k a + W k b ≤ 2 - T k)
      (by linarith) Tk.le
    have L4 := mul_le_mul (by linarith : 1 - A ≤ 1 - D) (by linarith [d1 k hks] :
      1 - T k ≤ 1 - d k) (by linarith) (by linarith)
    have L5 : l a k + W a b * l b k ≤ 1 + (1 - D) * (1 - d k) := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr L5) V0]

end ClearRows.Light
