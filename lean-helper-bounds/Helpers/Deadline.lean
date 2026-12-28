import Helpers.Chain
import ConstantTen.Basic

/-!
# Quotas at nested deadlines

`late j` is the set of labels that are late at deadline `j`. Either every nonempty closed family has
a member that satisfies all quotas, or there is an `Event`: an independent set of too many late
labels, together with an obstruction in the early labels that avoid its neighbours.
-/

namespace Helpers

open Finset Function
open ConstantTen (bl bl_eq_empty Closed)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {late : ℕ → Finset (ι × κ)} {q : ℕ → ℕ} {J : ℕ}

/-- Independent, with all quotas from `j` on. -/
def Quota (G : SimpleGraph (ι × κ)) (late : ℕ → Finset (ι × κ)) (q : ℕ → ℕ) (J j : ℕ)
    (τ : Finset (ι × κ)) : Prop :=
  Ind G τ ∧ ∀ i, j ≤ i → i < J → #(τ ∩ late i) ≤ q i

/-- Chains on faces with `b` labels in the rows of `I` that satisfy the quotas from `j` on. -/
def Good (G : SimpleGraph (ι × κ)) (late : ℕ → Finset (ι × κ)) (q : ℕ → ℕ) (J j : ℕ)
    (I : Finset ι) (b : ℕ) (c : Finset (ι × κ) → ZMod 2) : Prop :=
  ∀ τ, c τ ≠ 0 → #τ = b ∧ (∀ v ∈ τ, v.1 ∈ I) ∧ Quota G late q J j τ

/-- The early labels in the rows of `I` that avoid the neighbours of `A`. -/
def early (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (L : Finset (ι × κ)) (I : Finset ι)
    (A : Finset (ι × κ)) : Finset (ι × κ) :=
  {v | v.1 ∈ I ∧ v ∉ L ∧ ∀ a ∈ A, ¬ G.Adj a v}

/-- The failure at deadline `j`. -/
structure Event (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (late : ℕ → Finset (ι × κ))
    (q : ℕ → ℕ) (J j : ℕ) (I : Finset ι) (A : Finset (ι × κ)) : Prop where
  sub : A ⊆ late j
  ind : Ind G A
  rows : ∀ v ∈ A, v.1 ∈ I
  many : q j < #A
  few : #A ≤ #I
  later : ∀ i, j < i → i < J → #(A ∩ late i) ≤ q i
  obs : Obs G (early G (late j) I A) (#I - #A)

omit [Fintype ι] [Fintype κ] [DecidableRel G.Adj] in
theorem Quota.mono {j : ℕ} {σ τ : Finset (ι × κ)} (h : Quota G late q J j τ) (hs : σ ⊆ τ) :
    Quota G late q J j σ :=
  ⟨h.1.mono hs, fun i h1 h2 ↦ (card_le_card (inter_subset_inter_right hs)).trans (h.2 i h1 h2)⟩

omit [Fintype ι] [Fintype κ] [DecidableRel G.Adj] in
theorem Good.add {j : ℕ} {I : Finset ι} {b : ℕ} {c e : Finset (ι × κ) → ZMod 2}
    (hc : Good G late q J j I b c) (he : Good G late q J j I b e) :
    Good G late q J j I b (c + e) := fun τ hτ ↦ by
  by_cases h : c τ = 0
  · exact he τ fun h' ↦ hτ (by simp [h, h'])
  · exact hc τ h

omit [Fintype ι] [Fintype κ] [DecidableRel G.Adj] in
theorem Good.sum {j : ℕ} {I : Finset ι} {b : ℕ} {α : Type*} (s : Finset α)
    {c : α → Finset (ι × κ) → ZMod 2} (hc : ∀ i ∈ s, Good G late q J j I b (c i)) :
    Good G late q J j I b (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro τ hτ; simp at hτ
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hc a (mem_insert_self a s)).add (ih fun i hi ↦ hc i (mem_insert_of_mem hi))

omit [DecidableRel G.Adj] in
theorem Good.bd {j : ℕ} {I : Finset ι} {b : ℕ} {c : Finset (ι × κ) → ZMod 2}
    (hc : Good G late q J j I (b + 1) c) : Good G late q J j I b (bd c) := fun τ hτ ↦ by
  obtain ⟨v, hv, h⟩ := bd_ne hτ
  obtain ⟨h1, h2, h3⟩ := hc _ h
  rw [card_insert_of_notMem hv] at h1
  exact ⟨by omega, fun w hw ↦ h2 w (mem_insert_of_mem hw), h3.mono (subset_insert _ _)⟩

omit [Fintype ι] [Fintype κ] [DecidableRel G.Adj] in
theorem Good.rows {j : ℕ} {I I' : Finset ι} {b : ℕ} {c : Finset (ι × κ) → ZMod 2}
    (hc : Good G late q J j I b c) (h : I ⊆ I') : Good G late q J j I' b c := fun τ hτ ↦
  ⟨(hc τ hτ).1, fun v hv ↦ h ((hc τ hτ).2.1 v hv), (hc τ hτ).2.2⟩

/-- The faces with the largest number of late labels are removed. -/
theorem lower {j m : ℕ} {I : Finset ι} {T : Finset (ι × κ) → ZMod 2}
    (hanti : ∀ i, j < i → late i ⊆ late j) (hT : Good G late q J (j + 1) I #I T) (hm : q j ≤ m)
    (hTm : ∀ τ, T τ ≠ 0 → #(τ ∩ late j) ≤ m + 1)
    (hbd : ∀ τ, bd T τ ≠ 0 → #(τ ∩ late j) ≤ q j) (hn : ∀ A, ¬ Event G late q J j I A) :
    ∃ B, Good G late q J (j + 1) I (#I + 1) B ∧ ∀ τ, (T + bd B) τ ≠ 0 → #(τ ∩ late j) ≤ m := by
  set L := late j with hL
  -- the chain that remains when the late set `A` is erased
  let z (A σ : Finset (ι × κ)) : ZMod 2 := if σ ∩ L = ∅ then T (A ∪ σ) else 0
  have split {A σ : Finset (ι × κ)} (hA : A ⊆ L) (hσ : σ ∩ L = ∅) :
      (A ∪ σ) ∩ L = A ∧ #(A ∪ σ) = #A + #σ := by
    constructor
    · rw [union_inter_distrib_right, hσ, union_empty, inter_eq_left.2 hA]
    · refine card_union_of_disjoint (disjoint_left.2 fun v h1 h2 ↦ ?_)
      have : v ∈ σ ∩ L := mem_inter.2 ⟨h2, hA h1⟩
      simp [hσ] at this
  have fill (A : Finset (ι × κ)) : ∃ c, A ⊆ L → #A = m + 1 →
      On G (early G L I A) (#I - #A + 1) c ∧ bd c = z A ∧ (z A = 0 → c = 0) := by
    by_cases hA : A ⊆ L ∧ #A = m + 1
    swap
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hA⟩
    obtain ⟨hA, hAm⟩ := hA
    by_cases h0 : z A = 0
    · exact ⟨0, fun _ _ ↦ ⟨fun τ hτ ↦ by simp at hτ, by rw [bd_zero, h0], fun _ ↦ rfl⟩⟩
    obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 h0
    have hs₀ : σ₀ ∩ L = ∅ := by by_contra e; simp [z, e] at hσ₀
    simp only [z, hs₀, if_true, Pi.zero_apply] at hσ₀
    obtain ⟨a1, a2, a3⟩ := hT _ hσ₀
    have b1 := split hA hs₀
    have hOn : On G (early G L I A) (#I - #A) (z A) := by
      intro σ hσ
      have hs : σ ∩ L = ∅ := by by_contra e; simp [z, e] at hσ
      simp only [z, hs, if_true] at hσ
      obtain ⟨c1, c2, c3⟩ := hT _ hσ
      have c4 := split hA hs
      refine ⟨by omega, fun v hv ↦ ?_, c3.1.mono subset_union_right⟩
      refine mem_filter.2 ⟨mem_univ v, c2 v (mem_union_right _ hv), fun hh ↦ ?_, fun a ha ↦
        c3.1 a (mem_union_left _ ha) v (mem_union_right _ hv)⟩
      have : v ∈ σ ∩ L := mem_inter.2 ⟨hv, hh⟩
      simp [hs] at this
    have hcyc : bd (z A) = 0 := by
      funext σ
      by_cases hs : σ ∩ L = ∅
      · have h1 : bd T (A ∪ σ) = 0 := by
          by_contra h1
          have := hbd _ h1
          rw [(split hA hs).1] at this
          omega
        rw [Pi.zero_apply, ← h1]
        refine sum_congr rfl fun v _ ↦ ?_
        by_cases hvσ : v ∈ σ
        · simp [hvσ]
        by_cases hvA : v ∈ A
        · have : insert v σ ∩ L ≠ ∅ := fun e ↦ by
            have : v ∈ insert v σ ∩ L := by simp [hA hvA]
            simp [e] at this
          simp [z, this, hvA]
        rw [if_neg hvσ, if_neg (by simp [hvσ, hvA])]
        by_cases hvL : v ∈ L
        · have h2 : insert v σ ∩ L ≠ ∅ := fun e ↦ by
            have : v ∈ insert v σ ∩ L := by simp [hvL]
            simp [e] at this
          simp only [z, h2, if_false]
          by_contra h3
          have h4 := hTm _ (Ne.symm h3)
          rw [insert_inter_of_mem hvL, (split hA hs).1, card_insert_of_notMem hvA] at h4
          omega
        · have h2 : insert v σ ∩ L = ∅ := by rw [insert_inter_of_notMem hvL, hs]
          simp only [z, h2, if_true]
          rw [union_insert]
      · refine sum_eq_zero fun v _ ↦ ?_
        have : insert v σ ∩ L ≠ ∅ := fun e ↦ hs (by
          rw [← subset_empty, ← e]
          exact inter_subset_inter_right (subset_insert v σ))
        simp [z, this]
    by_contra hc
    refine hn A ⟨hA, a3.1.mono subset_union_left, fun v hv ↦ a2 v (mem_union_left _ hv), by omega,
      by omega, fun i h1 h2 ↦ (a3.mono subset_union_left).2 i h1 h2, z A, hOn, hcyc, ?_⟩
    rintro ⟨c, h1, h2⟩
    exact hc ⟨c, fun _ _ ↦ ⟨h1, h2, fun e ↦ absurd e h0⟩⟩
  choose c hc using fill
  let B : Finset (ι × κ) → ZMod 2 := fun τ ↦
    if #(τ ∩ L) = m + 1 then c (τ ∩ L) (τ \ L) else 0
  have hB : Good G late q J (j + 1) I (#I + 1) B := by
    intro τ hτ
    have hcard : #(τ ∩ L) = m + 1 := by by_contra e; simp [B, e] at hτ
    simp only [B, hcard, if_true] at hτ
    obtain ⟨h1, -, h3⟩ := hc (τ ∩ L) inter_subset_right hcard
    have h4 : z (τ ∩ L) ≠ 0 := fun e ↦ hτ (by rw [h3 e]; rfl)
    obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 h4
    have hs₀ : σ₀ ∩ L = ∅ := by by_contra e; simp [z, e] at hσ₀
    simp only [z, hs₀, if_true, Pi.zero_apply] at hσ₀
    obtain ⟨a1, a2, a3⟩ := hT _ hσ₀
    have b1 := split (A := τ ∩ L) inter_subset_right hs₀
    obtain ⟨c1, c2, c3⟩ := h1 _ hτ
    have hcard2 := card_inter_add_card_sdiff τ L
    have mem {v : ι × κ} (hv : v ∈ τ) (hvL : v ∉ L) := (mem_filter.1 (c2 (mem_sdiff.2 ⟨hv, hvL⟩))).2
    refine ⟨by omega, fun v hv ↦ ?_, fun x hx y hy a ↦ ?_, fun i h5 h6 ↦ ?_⟩
    · by_cases hvL : v ∈ L
      · exact a2 v (mem_union_left _ (mem_inter.2 ⟨hv, hvL⟩))
      · exact (mem hv hvL).1
    · by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L
      · exact a3.1 x (mem_union_left _ (mem_inter.2 ⟨hx, hxL⟩)) y
          (mem_union_left _ (mem_inter.2 ⟨hy, hyL⟩)) a
      · exact (mem hy hyL).2.2 x (mem_inter.2 ⟨hx, hxL⟩) a
      · exact (mem hx hxL).2.2 y (mem_inter.2 ⟨hy, hyL⟩) a.symm
      · exact c3 x (mem_sdiff.2 ⟨hx, hxL⟩) y (mem_sdiff.2 ⟨hy, hyL⟩) a
    · refine le_trans (card_le_card fun v hv ↦ ?_) (a3.2 i h5 h6)
      have := mem_inter.1 hv
      exact mem_inter.2 ⟨mem_union_left _ (mem_inter.2 ⟨this.1, hanti i (by omega) this.2⟩), this.2⟩
  refine ⟨B, hB, fun τ hτ ↦ ?_⟩
  by_contra! hcon
  rcases (show m + 1 ≤ #(τ ∩ L) from hcon).eq_or_lt with h1 | h1
  · refine hτ ?_
    have hz : z (τ ∩ L) (τ \ L) = T τ := by
      have : τ \ L ∩ L = ∅ := by ext v; simp
      simp only [z, this, if_true]
      rw [union_comm, sdiff_union_inter]
    have h2 : bd B τ = bd (c (τ ∩ L)) (τ \ L) := by
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hvL : v ∈ L
      · have h3 : c (τ ∩ L) (insert v (τ \ L)) = 0 := by
          by_contra h3
          have := ((hc (τ ∩ L) inter_subset_right h1.symm).1 _ h3).2.1 (mem_insert_self _ _)
          exact (mem_filter.1 this).2.2.1 hvL
        by_cases hv : v ∈ τ
        · simp [hv, hvL, h3]
        · have h4 : #(insert v τ ∩ L) ≠ m + 1 := by
            rw [insert_inter_of_mem hvL, card_insert_of_notMem (by simp [hv])]
            omega
          simp [B, h4, hv, h3]
      · by_cases hv : v ∈ τ
        · simp [hv, hvL]
        · have h4 : insert v τ ∩ L = τ ∩ L := insert_inter_of_notMem hvL
          have h5 : insert v τ \ L = insert v (τ \ L) := insert_sdiff_of_notMem _ hvL
          simp only [B, h4, h5, ← h1, if_true, hv, if_false, mem_sdiff, false_and]
    rw [Pi.add_apply, h2, (hc _ inter_subset_right h1.symm).2.1, hz]
    exact two_same _
  · have h2 : T τ = 0 := by
      by_contra h2
      have := hTm τ h2
      omega
    rw [Pi.add_apply, h2, zero_add] at hτ
    obtain ⟨v, -, h3⟩ := bd_ne hτ
    have h4 : #(insert v τ ∩ L) = m + 1 := by by_contra e; simp [B, e] at h3
    have := card_le_card (inter_subset_inter_right (u := L) (subset_insert v τ))
    omega

/-- All faces that violate the quota at `j` are removed. -/
theorem push {j : ℕ} {I : Finset ι} {T : Finset (ι × κ) → ZMod 2}
    (hanti : ∀ i, j < i → late i ⊆ late j) (hT : Good G late q J (j + 1) I #I T)
    (hbd : ∀ τ, bd T τ ≠ 0 → #(τ ∩ late j) ≤ q j) (hn : ∀ A, ¬ Event G late q J j I A) :
    ∃ B, Good G late q J (j + 1) I (#I + 1) B ∧ Good G late q J j I #I (T + bd B) := by
  have main (k : ℕ) : ∀ T, Good G late q J (j + 1) I #I T →
      (∀ τ, bd T τ ≠ 0 → #(τ ∩ late j) ≤ q j) → (∀ τ, T τ ≠ 0 → #(τ ∩ late j) ≤ q j + k) →
      ∃ B, Good G late q J (j + 1) I (#I + 1) B ∧
        ∀ τ, (T + bd B) τ ≠ 0 → #(τ ∩ late j) ≤ q j := by
    induction k with
    | zero =>
      intro T _ _ h
      exact ⟨0, fun τ hτ ↦ by simp at hτ, by simpa [bd_zero] using h⟩
    | succ k ih =>
      intro T h1 h2 h3
      obtain ⟨B, b1, b2⟩ := lower hanti h1 (Nat.le_add_right _ k) h3 h2 hn
      obtain ⟨B', b3, b4⟩ := ih (T + bd B) (h1.add b1.bd)
        (by rw [bd_add, bd_bd, add_zero]; exact h2) b2
      exact ⟨B + B', b1.add b3, by rw [bd_add, ← add_assoc]; exact b4⟩
  obtain ⟨B, h1, h2⟩ := main #I T hT hbd fun τ hτ ↦ by
    have := card_le_card (inter_subset_left (s₁ := τ) (s₂ := late j))
    have := (hT τ hτ).1
    omega
  refine ⟨B, h1, fun τ hτ ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := hT.add h1.bd τ hτ
  refine ⟨a1, a2, a3.1, fun i h3 h4 ↦ ?_⟩
  rcases h3.eq_or_lt with rfl | h3
  · exact h2 τ hτ
  · exact a3.2 i h3 h4

/-- The labels of a word. -/
def word (X : ι → κ) : Finset (ι × κ) := univ.image fun i ↦ (i, X i)

omit [Fintype κ] in
@[simp] theorem mem_word {X : ι → κ} {v : ι × κ} : v ∈ word X ↔ X v.1 = v.2 := by
  simp only [word, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨v.1, by rw [h]⟩

omit [Fintype κ] in
theorem word_card (X : ι → κ) : #(word X) = Fintype.card ι := by
  rw [word, card_image_of_injective _ fun a b e ↦ (Prod.mk.inj e).1, card_univ]

/-- A boundary meets the family in an even number of words. -/
theorem even_words {d : ℕ} {F : Finset (ι → κ)} (h : Closed G d F)
    {B : Finset (ι × κ) → ZMod 2} (hB : ∀ τ, B τ ≠ 0 → Ind G τ) :
    ∑ X ∈ F, bd B (word X) = 0 := by
  have e (X : ι → κ) : bd B (word X) =
      ∑ v : ι × κ, if v ∈ word X then 0 else B (insert v (word X)) := rfl
  simp only [e]
  rw [← sum_product' F univ fun X v ↦ if v ∈ word X then 0 else B (insert v (word X)),
    ← sum_filter_ne_zero]
  have key {p : (ι → κ) × (ι × κ)} (hp : p ∈ {p ∈ F ×ˢ (univ : Finset (ι × κ)) |
      (if p.2 ∈ word p.1 then 0 else B (insert p.2 (word p.1))) ≠ 0}) :
      p.1 ∈ F ∧ p.1 p.2.1 ≠ p.2.2 ∧ B (insert p.2 (word p.1)) ≠ 0 := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    by_cases h3 : p.2 ∈ word p.1
    · simp [h3] at h2
    · rw [if_neg h3] at h2
      exact ⟨(mem_product.1 h1).1, fun e ↦ h3 (mem_word.2 e), h2⟩
  have same (X : ι → κ) (v : ι × κ) : insert (v.1, X v.1) (word (update X v.1 v.2)) =
      insert v (word X) := by
    ext ⟨i, a⟩
    simp only [mem_insert, mem_word]
    by_cases hi : i = v.1
    · subst hi
      simp only [update_self, Prod.mk.injEq, true_and, Prod.ext_iff]
      constructor <;> rintro (h | h) <;> simp [h]
    · simp [update_of_ne hi, Prod.ext_iff, hi]
  refine sum_involution (fun p _ ↦ (update p.1 p.2.1 p.2.2, (p.2.1, p.1 p.2.1)))
    (fun p hp ↦ ?_) (fun p hp _ e ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨h1, h2, h3⟩ := key hp
    rw [if_neg (by simpa using h2), if_neg (by simpa using h2.symm), same]
    exact two_same _
  · obtain ⟨h1, h2, h3⟩ := key hp
    exact h2 (congrArg (fun x ↦ x.2.2) e)
  · obtain ⟨h1, h2, h3⟩ := key hp
    refine mem_filter.2 ⟨mem_product.2 ⟨h.move _ h1 _ (bl_eq_empty.2 fun j ↦ ?_), mem_univ _⟩, ?_⟩
    · exact hB _ h3 _ (mem_insert_self _ _) _ (mem_insert_of_mem (by simp))
    · dsimp only
      rw [if_neg (by simpa using h2.symm), same]
      exact h3
  · simp

/-- One deadline. The boundary condition and the parity in the family survive. -/
theorem stage {d : ℕ} {F : Finset (ι → κ)} (h : Closed G d F) {j : ℕ} (hj : j < J)
    (hanti : ∀ i, j < i → late i ⊆ late j) (hn : ∀ I A, ¬ Event G late q J j I A)
    {C : Finset ι → Finset (ι × κ) → ZMod 2} (hC : ∀ I, Good G late q J (j + 1) I #I (C I))
    (hb : ∀ I, bd (C I) = ∑ i ∈ I, C (I.erase i)) :
    ∃ C' : Finset ι → Finset (ι × κ) → ZMod 2, (∀ I, Good G late q J j I #I (C' I)) ∧
      (∀ I, bd (C' I) = ∑ i ∈ I, C' (I.erase i)) ∧
      ∑ X ∈ F, C' univ (word X) = ∑ X ∈ F, C univ (word X) := by
  let new (B : Finset ι → Finset (ι × κ) → ZMod 2) (I : Finset ι) : Finset (ι × κ) → ZMod 2 :=
    C I + ∑ i ∈ I, B (I.erase i)
  let ok (B : Finset ι → Finset (ι × κ) → ZMod 2) (I : Finset ι) : Prop :=
    Good G late q J (j + 1) I (#I + 1) (B I) ∧ Good G late q J j I #I (new B I + bd (B I))
  have twice (B : Finset ι → Finset (ι × κ) → ZMod 2) (I : Finset ι) :
      ∑ i ∈ I, ∑ k ∈ I.erase i, B ((I.erase i).erase k) = 0 := by
    rw [sum_sigma']
    refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun p _ ↦ ?_) (fun p hp _ e ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · dsimp only
      rw [erase_right_comm]
      funext τ
      exact two_same _
    · have h1 := (mem_sigma.1 hp).2
      have h2 : p.2 = p.1 := congrArg Sigma.fst e
      exact ne_of_mem_erase h1 h2
    · have h1 := mem_sigma.1 hp
      have h2 := mem_erase.1 h1.2
      exact mem_sigma.2 ⟨h2.2, mem_erase.2 ⟨h2.1.symm, h1.1⟩⟩
  have boundary (B : Finset ι → Finset (ι × κ) → ZMod 2) (I : Finset ι) :
      bd (new B I) = ∑ i ∈ I, (new B (I.erase i) + bd (B (I.erase i))) := by
    simp only [new]
    rw [bd_add, bd_sum, hb, sum_add_distrib, sum_add_distrib, twice, add_zero]
  have build (N : ℕ) : ∃ B, ∀ I : Finset ι, #I < N → ok B I := by
    induction N with
    | zero => exact ⟨0, fun I hI ↦ by omega⟩
    | succ N ih =>
      obtain ⟨B, hB⟩ := ih
      have ex (I : Finset ι) : ∃ b, #I = N → Good G late q J (j + 1) I (#I + 1) b ∧
          Good G late q J j I #I (new B I + bd b) := by
        by_cases hI : #I = N
        swap
        · exact ⟨0, fun h ↦ absurd h hI⟩
        have small {i : ι} (hi : i ∈ I) : #(I.erase i) < N := by
          rw [card_erase_of_mem hi]
          have := card_pos.2 ⟨i, hi⟩
          omega
        have h1 : Good G late q J (j + 1) I #I (new B I) := by
          refine (hC I).add (Good.sum I fun i hi ↦ ?_)
          have h2 := (hB _ (small hi)).1
          rw [card_erase_add_one hi] at h2
          exact h2.rows (erase_subset _ _)
        have h2 (τ) (hτ : bd (new B I) τ ≠ 0) : #(τ ∩ late j) ≤ q j := by
          rw [boundary, Finset.sum_apply] at hτ
          obtain ⟨i, hi, h3⟩ := exists_ne_zero_of_sum_ne_zero hτ
          have h4 := ((hB _ (small hi)).2 τ h3).2.2.2
          exact h4 j le_rfl hj
        obtain ⟨b, h3, h4⟩ := push hanti h1 h2 (hn I)
        exact ⟨b, fun _ ↦ ⟨h3, h4⟩⟩
      choose b hb' using ex
      refine ⟨fun I ↦ if #I = N then b I else B I, fun I hI ↦ ?_⟩
      have low {I : Finset ι} (hI : #I ≤ N) :
          new (fun I ↦ if #I = N then b I else B I) I = new B I := by
        simp only [new]
        congr 1
        refine sum_congr rfl fun i hi ↦ if_neg ?_
        have := card_pos.2 ⟨i, hi⟩
        rw [card_erase_of_mem hi]
        omega
      have hI' : #I ≤ N := by omega
      by_cases e : #I = N
      · simp only [ok, low hI', if_pos e]
        exact hb' I e
      · simp only [ok, low hI', if_neg e]
        exact hB I (by omega)
  obtain ⟨B, hB⟩ := build (Fintype.card ι + 1)
  have hB' (I : Finset ι) : ok B I := hB I (Nat.lt_succ_of_le (card_le_univ I))
  refine ⟨fun I ↦ new B I + bd (B I), fun I ↦ (hB' I).2, fun I ↦ ?_, ?_⟩
  · dsimp only
    rw [bd_add, bd_bd, add_zero, boundary]
  · simp only [new, Pi.add_apply, sum_add_distrib]
    rw [even_words h fun τ hτ ↦ ((hB' univ).1 τ hτ).2.2.1, add_zero, add_eq_left]
    refine sum_eq_zero fun X _ ↦ ?_
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ ↦ ?_
    by_contra h1
    exact absurd (((hB' (univ.erase i)).1 _ h1).2.1 (i, X i) (by simp)) (by simp)

/-- **All quotas in one member of the family**, unless there is an event. -/
theorem all_quotas {d : ℕ} {F : Finset (ι → κ)} (h : Closed G d F) (hF : F.Nonempty)
    (hanti : ∀ j i, j < i → late i ⊆ late j)
    (hn : ∀ j < J, ∀ I A, ¬ Event G late q J j I A) :
    ∃ X ∈ F, ∀ j < J, #(word X ∩ late j) ≤ q j := by
  obtain ⟨X₀, hX₀⟩ := hF
  let part (I : Finset ι) : Finset (ι × κ) := I.image fun i ↦ (i, X₀ i)
  have hpart (I : Finset ι) (i : ι) (hi : i ∈ I) : part I = insert (i, X₀ i) (part (I.erase i)) := by
    simp only [part]
    conv_lhs => rw [← insert_erase hi, image_insert]
  have mem (I : Finset ι) (v : ι × κ) : v ∈ part I ↔ v.1 ∈ I ∧ X₀ v.1 = v.2 := by
    simp only [part, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨v.1, h1, by rw [h2]⟩
  have main (k : ℕ) (hk : k ≤ J) : ∃ C : Finset ι → Finset (ι × κ) → ZMod 2,
      (∀ I, Good G late q J (J - k) I #I (C I)) ∧ (∀ I, bd (C I) = ∑ i ∈ I, C (I.erase i)) ∧
      ∑ X ∈ F, C univ (word X) = 1 := by
    induction k with
    | zero =>
      refine ⟨fun I τ ↦ if τ = part I then 1 else 0, fun I τ hτ ↦ ?_, fun I ↦ ?_, ?_⟩
      · have e : τ = part I := by by_contra e; simp [e] at hτ
        subst e
        refine ⟨card_image_of_injective _ fun a b e ↦ (Prod.mk.inj e).1,
          fun v hv ↦ ((mem I v).1 hv).1, fun x hx y hy a ↦ ?_, fun i h1 h2 ↦ by omega⟩
        have h1 := ((mem I x).1 hx).2
        have h2 := ((mem I y).1 hy).2
        refine h.indep X₀ hX₀ x.1 y.1 ?_
        rwa [h1, h2]
      · funext τ
        rw [Finset.sum_apply]
        simp only [bd]
        have e1 : ∑ i ∈ I, (if τ = part (I.erase i) then (1 : ZMod 2) else 0) =
            ∑ v ∈ part I, if τ = part (I.erase v.1) then 1 else 0 := by
          simp only [part]
          rw [sum_image fun a _ b _ e ↦ (Prod.mk.inj e).1]
        rw [e1, ← sum_subset (subset_univ (part I))]
        · refine sum_congr rfl fun v hv ↦ ?_
          have hv' := (mem I v).1 hv
          have hv2 : v = (v.1, X₀ v.1) := by rw [hv'.2]
          have h1 := hpart I v.1 hv'.1
          rw [← hv2] at h1
          have h2 : v ∉ part (I.erase v.1) := by simp [mem]
          by_cases h3 : v ∈ τ
          · rw [if_pos h3, if_neg]
            rintro rfl
            exact h2 h3
          · rw [if_neg h3]
            refine if_congr ⟨fun e ↦ ?_, fun e ↦ by rw [e, h1]⟩ rfl rfl
            rw [h1] at e
            rw [← erase_insert h3, e, erase_insert h2]
        · intro v _ hv
          split_ifs with h1 h2
          · rfl
          · exact absurd (by rw [← h2]; exact mem_insert_self v τ) hv
          · rfl
      · have e : part univ = word X₀ := rfl
        simp only [e]
        rw [sum_eq_single X₀]
        · simp
        · intro X _ hX
          refine if_neg fun h1 ↦ hX (funext fun i ↦ ?_)
          have : (i, X i) ∈ word X₀ := by rw [← h1]; simp
          exact (mem_word.1 this).symm
        · exact fun h1 ↦ absurd hX₀ h1
    | succ k ih =>
      obtain ⟨C, h1, h2, h3⟩ := ih (by omega)
      have e : J - k = J - (k + 1) + 1 := by omega
      rw [e] at h1
      obtain ⟨C', h4, h5, h6⟩ := stage h (by omega) (hanti (J - (k + 1))) (hn _ (by omega)) h1 h2
      exact ⟨C', h4, h5, h6.trans h3⟩
  obtain ⟨C, h1, -, h3⟩ := main J le_rfl
  obtain ⟨X, hX, h4⟩ := exists_ne_zero_of_sum_ne_zero (h3.trans_ne one_ne_zero)
  exact ⟨X, hX, fun j hj ↦ (h1 univ _ h4).2.2.2 j (by omega) hj⟩

end Helpers
