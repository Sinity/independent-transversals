import Counts
noncomputable section
namespace Six
open Finset
variable {R : Type*} [Fintype R] [DecidableEq R]
variable {Z x : R → ℝ} {e : R → R → ℝ} {δ : ℝ}

omit [Fintype R] [DecidableEq R] in
lemma best (U : Finset R) (hu : 1 < U.card) (f : R → R → ℝ) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → f a b ≤ f i j := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hu
  obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_max_image U.offDiag (fun p ↦ f p.1 p.2)
    ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp hij
  exact ⟨i,hi,j,hj,hn,fun k hk l hl hkl ↦ hm (k,l) (mem_offDiag.mpr ⟨hk,hl,hkl⟩)⟩

namespace Counts
variable (h : Counts Z x e δ)
include h

lemma anySingle (r : R) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ k, k ≠ r → (ρ x e δ r k)^2 ≤ C) :
    5+3*(δ-x r)-C ≤ Z r := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (univ.erase r).card by
    rw [card_erase_of_mem (mem_univ r),card_univ,h.six]; decide)
  linarith [h.singleBound hij (mem_erase.mp hi).1 (mem_erase.mp hj).1 hc hm,
    sq_nonneg (τ (e i j))]

lemma firstCap {o k : R} {t : ℝ} (hk : k ≠ o) (ht : t ≤ 1) (hx : x o = δ+t) :
    ρ x e δ o k ≤ 1-t := by
  obtain ⟨a,b⟩ := h.pair hk.symm
  unfold ρ
  apply max_le <;> linarith

/-- The bounds for a large deficit, and the only case in which the last one is attained. -/
lemma highData {o : R} {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hd : t ≤ δ) (hx : x o = δ+t) : 4-2*t ≤ Z o ∧ (∀ i ∈ univ.erase o, 4+4*t ≤ Z i) ∧
      ∀ i ∈ univ.erase o, 22+18*t ≤ ∑ j ∈ (univ.erase o).erase i, Z j ∧
        (∑ j ∈ (univ.erase o).erase i, Z j = 22+18*t → t = 1 ∧ δ = 1) := by
  refine ⟨?_,?_,?_⟩
  · have hh := h.anySingle o (sq_nonneg (1-t)) (fun k hk ↦
      pow_le_pow_left₀ (le_max_left _ _) (h.firstCap hk ht' hx) 2)
    nlinarith
  · intro i hi
    have hn := (mem_erase.mp hi).1
    have hxi := (h.pair hn).1
    have hh := h.anySingle i (sq_nonneg (1-t)) (fun k hk ↦ by
      have hh := (h.pair hk).2
      rw [h.sym k i] at hh
      apply pow_le_pow_left₀ (le_max_left _ _)
      apply max_le <;> linarith)
    nlinarith
  · intro i hi
    have hq := sum_sq_le_sq_sum_of_nonneg (s := univ.erase o) (f := x) (fun k _ ↦ h.nn k)
    rw [sum_erase_eq_sub (mem_univ o),sum_erase_eq_sub (mem_univ o),h.total,hx] at hq
    have hX : X x ≤ 2*(δ^2+t^2) := by unfold X; linarith
    have hb : ∑ j ∈ (univ.erase o).erase i, x j ≤ δ-t := by
      rw [sum_erase_eq_sub hi,sum_erase_eq_sub (mem_univ o),h.total]
      linarith [h.nn i]
    have hf := h.four o i (mem_erase.mp hi).1 (by linarith)
    exact ⟨fourSum ht hd hX hb hf,fun he ↦ fourSum_eq ht hd hX hb (hf.trans_eq he)⟩

lemma high {o : R} {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hd : t ≤ δ) (hx : x o = δ+t) : Result univ Z := by
  obtain ⟨hz,lo,hs⟩ := h.highData ht ht' hd hx
  exact highBranch (by rw [card_univ,h.six]) (mem_univ o) ht ht' hz lo fun i hi ↦ (hs i hi).1

lemma gain {o i j : R} {t : ℝ} (hij : i ≠ j) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : t ≤ δ) (hx : 0 < t → x o = δ+t) :
    (ρ x e δ i j)^2 - (τ (e i j))^2 ≤ 2*(1-t)*δ := by
  rcases le_or_gt (ρ x e δ i j) (τ (e i j)) with hle|hlt
  · have hh : (ρ x e δ i j)^2 ≤ (τ (e i j))^2 := pow_le_pow_left₀ (le_max_left _ _) hle 2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (ht.trans hd)]
  have he : δ < x i+x j := by
    by_contra! hh
    apply (not_le.mpr hlt)
    exact max_le_max le_rfl (by linarith)
  have hc : ρ x e δ i j ≤ 1-t := by
    rcases ht.eq_or_lt with heq|hp
    · rw [← heq,sub_zero]; exact h.r1 hij
    by_cases hi : i = o
    · subst i; exact h.firstCap hij.symm ht' (hx hp)
    by_cases hj : j = o
    · subst j; rw [h.rs]; exact h.firstCap hij ht' (hx hp)
    linarith [(h.triple hij hi hj).1,hx hp]
  have hu : ρ x e δ i j - τ (e i j) ≤ δ := by
    rw [sub_le_iff_le_add]; unfold ρ τ
    apply max_le <;> linarith [le_max_left (0:ℝ) (e i j-1),le_max_right (0:ℝ) (e i j-1),
      (h.pair hij).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht'),
    mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hc)]
