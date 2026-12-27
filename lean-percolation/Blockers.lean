import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push

/-!
# Minimum blocking sets and sampling

Set-family bounds and their arithmetic consequences, algebra for Poisson
splits, and exact numerical comparisons for the split rings. The passage
from a graph to its two intersecting-closed families is a written proof.
-/

namespace Percolation

open Finset
open scoped Classical

section SetFamily

variable {α : Type*} [DecidableEq α]

/-- An intersecting-closed family of nonempty finite sets. -/
structure IsIntersectingClosed (F : Finset (Finset α)) : Prop where
  nonempty : ∀ X ∈ F, X.Nonempty
  inter_mem : ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).Nonempty → X ∩ Y ∈ F
  union_mem : ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).Nonempty → X ∪ Y ∈ F

/-- Covering relation in the poset `(F, ⊆)`: `A` is a maximal proper subset of `B` in `F`. -/
def Covers (F : Finset (Finset α)) (A B : Finset α) : Prop :=
  A ∈ F ∧ B ∈ F ∧ A ⊂ B ∧ ∀ Z ∈ F, A ⊂ Z → ¬ (Z ⊂ B)

/-- No element of `F` with two intersecting maximal proper subsets has a third. -/
def NoThirdPred (F : Finset (Finset α)) : Prop :=
  ∀ X ∈ F, ∀ A₁ A₂ A₃,
    Covers F A₁ X → Covers F A₂ X → Covers F A₃ X →
    A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ → Disjoint A₁ A₂

/-- Restriction of `F` to subsets of `S`. -/
def restrict (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F.filter (· ⊆ S)

lemma mem_restrict {F : Finset (Finset α)} {S X : Finset α} :
    X ∈ restrict F S ↔ X ∈ F ∧ X ⊆ S := by
  simp [restrict]

lemma isIntersectingClosed_restrict {F : Finset (Finset α)} (hF : IsIntersectingClosed F)
    (S : Finset α) : IsIntersectingClosed (restrict F S) where
  nonempty X hX := hF.nonempty X (mem_restrict.mp hX).1
  inter_mem X hX Y hY hne := by
    rw [mem_restrict] at hX hY ⊢
    exact ⟨hF.inter_mem X hX.1 Y hY.1 hne, Finset.inter_subset_left.trans hX.2⟩
  union_mem X hX Y hY hne := by
    rw [mem_restrict] at hX hY ⊢
    exact ⟨hF.union_mem X hX.1 Y hY.1 hne, Finset.union_subset hX.2 hY.2⟩

lemma covers_of_covers_restrict {F : Finset (Finset α)} {S A B : Finset α}
    (h : Covers (restrict F S) A B) : Covers F A B := by
  rcases h with ⟨hA, hB, hAB, hmax⟩
  rw [mem_restrict] at hA hB
  refine ⟨hA.1, hB.1, hAB, fun Z hZ hAZ hZB => ?_⟩
  have hZS : Z ⊆ S := hZB.1.trans hB.2
  exact hmax Z (mem_restrict.mpr ⟨hZ, hZS⟩) hAZ hZB

lemma noThirdPred_restrict {F : Finset (Finset α)} (hN : NoThirdPred F) (S : Finset α) :
    NoThirdPred (restrict F S) := by
  intro X hX A₁ A₂ A₃ h₁ h₂ h₃ h12 h13 h23
  exact hN X (mem_restrict.mp hX).1 A₁ A₂ A₃
    (covers_of_covers_restrict h₁) (covers_of_covers_restrict h₂) (covers_of_covers_restrict h₃)
    h12 h13 h23

/-- Every element of `F` is contained in a maximal element of `F`. -/
lemma exists_maximal_superset {F : Finset (Finset α)} {X : Finset α} (hX : X ∈ F) :
    ∃ M ∈ F, X ⊆ M ∧ ∀ Z ∈ F, M ⊆ Z → Z = M := by
  let S := F.filter (X ⊆ ·)
  have hS : S.Nonempty := ⟨X, mem_filter.mpr ⟨hX, Subset.rfl⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card hS
  rw [mem_filter] at hMS
  refine ⟨M, hMS.1, hMS.2, fun Z hZ hMZ => ?_⟩
  have hZS : Z ∈ S := mem_filter.mpr ⟨hZ, hMS.2.trans hMZ⟩
  have hle : Z.card ≤ M.card := hMmax Z hZS
  exact (Finset.eq_of_subset_of_card_le hMZ hle).symm

/-- Every proper subset `A ⊂ X` in `F` extends to a maximal proper subset `Y` covering `X`. -/
lemma exists_cover_between {F : Finset (Finset α)} {A X : Finset α}
    (hA : A ∈ F) (hX : X ∈ F) (hAX : A ⊂ X) :
    ∃ Y, A ⊆ Y ∧ Covers F Y X := by
  let S := F.filter (fun Z => A ⊆ Z ∧ Z ⊂ X)
  have hS : S.Nonempty := ⟨A, mem_filter.mpr ⟨hA, Subset.rfl, hAX⟩⟩
  obtain ⟨Y, hYS, hYmax⟩ := S.exists_max_image Finset.card hS
  rw [mem_filter] at hYS
  refine ⟨Y, hYS.2.1, hYS.1, hX, hYS.2.2, fun Z hZ hYZ hZX => ?_⟩
  have hZS : Z ∈ S := mem_filter.mpr ⟨hZ, hYS.2.1.trans hYZ.1, hZX⟩
  have hle : Z.card ≤ Y.card := hYmax Z hZS
  have hlt : Y.card < Z.card := Finset.card_lt_card hYZ
  omega

/-- Distinct maximal elements of an intersecting-closed family are disjoint. -/
lemma maximal_pairwise_disjoint {F : Finset (Finset α)} (hF : IsIntersectingClosed F) :
    let Max := F.filter (fun M => ∀ Z ∈ F, M ⊆ Z → Z = M)
    (Max : Set (Finset α)).PairwiseDisjoint id := by
  intro Max M₁ hM₁ M₂ hM₂ hne
  simp only [Max, mem_coe, mem_filter] at hM₁ hM₂
  rw [Function.onFun, id, id, Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  have hinter : (M₁ ∩ M₂).Nonempty := Finset.ne_empty_iff_nonempty.mp hne_inter
  have hu : M₁ ∪ M₂ ∈ F := hF.union_mem M₁ hM₁.1 M₂ hM₂.1 hinter
  have h1 : M₁ ∪ M₂ = M₁ := hM₁.2 (M₁ ∪ M₂) hu Finset.subset_union_left
  have h2 : M₁ ∪ M₂ = M₂ := hM₂.2 (M₁ ∪ M₂) hu Finset.subset_union_right
  exact hne (h1.symm.trans h2)

/-- Helper: sum of cardinalities of pairwise disjoint subsets of `E` is at most `E.card`. -/
lemma sum_card_le_of_pairwiseDisjoint {S : Finset (Finset α)} {E : Finset α}
    (hdisj : (S : Set (Finset α)).PairwiseDisjoint id)
    (hsub : ∀ A ∈ S, A ⊆ E) :
    ∑ A ∈ S, A.card ≤ E.card := by
  calc ∑ A ∈ S, A.card
      = (S.biUnion id).card := (Finset.card_biUnion hdisj).symm
    _ ≤ E.card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_biUnion] at hx
        obtain ⟨A, hA, hxA⟩ := hx
        exact hsub A hA hxA

/-- Arithmetic lemma: `∑ a_i (a_i + 1) ≤ (∑ a_i) ((∑ a_i) + 1)`. -/
lemma sum_mul_succ_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i * (f i + 1) ≤ (∑ i ∈ s, f i) * ((∑ i ∈ s, f i) + 1) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set S := ∑ i ∈ s, f i
    have hcross : f a * (f a + 1) + S * (S + 1) ≤ (f a + S) * (f a + S + 1) := by
      have : (f a + S) * (f a + S + 1) = f a * (f a + 1) + S * (S + 1) + 2 * f a * S := by ring
      omega
    omega

/-- Arithmetic lemma with bonus `+ 2` when `s` has at least two positive terms. -/
lemma sum_mul_succ_add_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcard : 2 ≤ s.card) (hpos : ∀ i ∈ s, 1 ≤ f i) :
    2 + ∑ i ∈ s, f i * (f i + 1) ≤ (∑ i ∈ s, f i) * ((∑ i ∈ s, f i) + 1) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs' : 1 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hsum_er : 1 ≤ ∑ i ∈ s.erase a, f i := by
    calc 1 ≤ f b := hpos b (Finset.mem_of_mem_erase hb)
      _ ≤ ∑ i ∈ s.erase a, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
  have hfa : 1 ≤ f a := hpos a ha
  have ih := sum_mul_succ_le (s.erase a) f
  rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase s _ ha]
  set S := ∑ i ∈ s.erase a, f i
  have h2 : 2 ≤ 2 * f a * S := by nlinarith
  have hid : (f a + S) * (f a + S + 1) = f a * (f a + 1) + S * (S + 1) + 2 * f a * S := by ring
  omega

/-- Arithmetic lemma for stability: if `s` has `≥ 2` positive terms with `∑ f i ≤ m`,
    then `∑ f i * (f i + 1) ≤ m * (m - 1) + 2`. -/
lemma sum_mul_succ_le_of_two_parts {ι : Type*} (s : Finset ι) (f : ι → ℕ) {m : ℕ}
    (hcard : 2 ≤ s.card) (hpos : ∀ i ∈ s, 1 ≤ f i) (hsum : ∑ i ∈ s, f i ≤ m) :
    ∑ i ∈ s, f i * (f i + 1) ≤ m * (m - 1) + 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs' : 1 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hS1 : 1 ≤ ∑ i ∈ s.erase a, f i := by
    calc 1 ≤ f b := hpos b (Finset.mem_of_mem_erase hb)
      _ ≤ ∑ i ∈ s.erase a, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
  have hfa : 1 ≤ f a := hpos a ha
  have ih := sum_mul_succ_le (s.erase a) f
  rw [← Finset.add_sum_erase s _ ha] at hsum ⊢
  set S := ∑ i ∈ s.erase a, f i
  have hle_m : f a + S ≤ m := hsum
  have hkey : f a * (f a + 1) + S * (S + 1) ≤ (f a + S) * (f a + S - 1) + 2 := by
    have h1 : 1 ≤ f a + S := by omega
    zify [h1]
    nlinarith
  have hmono : (f a + S) * (f a + S - 1) ≤ m * (m - 1) :=
    Nat.mul_le_mul hle_m (Nat.sub_le_sub_right hle_m 1)
  omega

/-- Key chain lemma in Case B2 of Set-family bound : if `A₁` is a maximal proper subset of `E` in `F`,
    `B = E \ A₁`, and `T = {X ∈ F | (X ∩ A₁).Nonempty ∧ (X ∩ B).Nonempty}`, then
    (a) `B ⊆ X` for every `X ∈ T`, and
    (b) `T` is totally ordered by `⊆`, hence `T.card ≤ A₁.card`. -/
lemma crossing_chain_card_le {F : Finset (Finset α)} {E A₁ : Finset α}
    (hF : IsIntersectingClosed F) (hN : NoThirdPred F) (hsub : ∀ X ∈ F, X ⊆ E)
    (hA₁ : Covers F A₁ E) :
    let B := E \ A₁
    let T := F.filter (fun X => (X ∩ A₁).Nonempty ∧ (X ∩ B).Nonempty)
    T.card ≤ A₁.card := by
  intro B T
  have hA₁_mem : A₁ ∈ F := hA₁.1
  have hA₁_ssub : A₁ ⊂ E := hA₁.2.2.1
  have hB_ne : B.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hA₁_ssub.2 h)
  have hB_sub : ∀ X ∈ T, B ⊆ X := by
    intro X hX
    rw [mem_filter] at hX
    have hu_mem : X ∪ A₁ ∈ F := hF.union_mem X hX.1 A₁ hA₁_mem hX.2.1
    have hA₁_sub_u : A₁ ⊆ X ∪ A₁ := Finset.subset_union_right
    have hu_sub_E : X ∪ A₁ ⊆ E := Finset.union_subset (hsub X hX.1) hA₁_ssub.1
    have hA₁_ssub_u : A₁ ⊂ X ∪ A₁ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hA₁_sub_u, ?_⟩
      intro heq
      obtain ⟨x, hx⟩ := hX.2.2
      rw [mem_inter, mem_sdiff] at hx
      have : x ∈ A₁ := heq ▸ Finset.mem_union_left A₁ hx.1
      exact hx.2.2 this
    have hu_eq_E : X ∪ A₁ = E := by
      by_contra hne
      have : X ∪ A₁ ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hu_sub_E, hne⟩
      exact hA₁.2.2.2 (X ∪ A₁) hu_mem hA₁_ssub_u this
    intro x hx
    have hxE : x ∈ E := (mem_sdiff.mp hx).1
    have hxA₁ : x ∉ A₁ := (mem_sdiff.mp hx).2
    rw [← hu_eq_E, mem_union] at hxE
    exact hxE.resolve_right hxA₁
  -- Show `T` is a chain under `⊆`
  have hchain : ∀ U ∈ T, ∀ V ∈ T, U ⊆ V ∨ V ⊆ U := by
    intro U hU V hV
    by_contra hnc
    push Not at hnc
    rcases hnc with ⟨hUV, hVU⟩
    have hU_mem : U ∈ F := (mem_filter.mp hU).1
    have hV_mem : V ∈ F := (mem_filter.mp hV).1
    have hBU : B ⊆ U := hB_sub U hU
    have hBV : B ⊆ V := hB_sub V hV
    have hinter_ne : (U ∩ V).Nonempty := hB_ne.mono (Finset.subset_inter hBU hBV)
    set W := U ∪ V
    have hW_mem : W ∈ F := hF.union_mem U hU_mem V hV_mem hinter_ne
    have hU_ssub : U ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h =>
      hVU (h ▸ Finset.subset_union_right)⟩
    have hV_ssub : V ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h =>
      hUV (h ▸ Finset.subset_union_left)⟩
    obtain ⟨Y₁, hUY₁, hY₁⟩ := exists_cover_between hU_mem hW_mem hU_ssub
    obtain ⟨Y₂, hVY₂, hY₂⟩ := exists_cover_between hV_mem hW_mem hV_ssub
    have hY₁₂ : Y₁ ≠ Y₂ := by
      intro heq
      have hW_sub : W ⊆ Y₁ := Finset.union_subset hUY₁ (heq ▸ hVY₂)
      exact hY₁.2.2.1.2 hW_sub
    have hWA₁_ne : (W ∩ A₁).Nonempty :=
      (mem_filter.mp hU).2.1.mono (Finset.inter_subset_inter_right Finset.subset_union_left)
    have hWA₁_mem : W ∩ A₁ ∈ F := hF.inter_mem W hW_mem A₁ hA₁_mem hWA₁_ne
    have hWA₁_ssub : W ∩ A₁ ⊂ W := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      intro heq
      obtain ⟨x, hxB⟩ := hB_ne
      have hxW : x ∈ W := Finset.subset_union_left (hBU hxB)
      rw [← heq, mem_inter] at hxW
      exact (mem_sdiff.mp hxB).2 hxW.2
    obtain ⟨P₃, hWA₁P₃, hP₃⟩ := exists_cover_between hWA₁_mem hW_mem hWA₁_ssub
    have hW_sub_E : W ⊆ E := hsub W hW_mem
    have hY₁_ne_P₃ : Y₁ ≠ P₃ := by
      intro heq
      have hW_sub : W ⊆ Y₁ := by
        intro x hxW
        by_cases hxA₁ : x ∈ A₁
        · exact heq ▸ hWA₁P₃ (mem_inter.mpr ⟨hxW, hxA₁⟩)
        · exact hUY₁ (hBU (mem_sdiff.mpr ⟨hW_sub_E hxW, hxA₁⟩))
      exact hY₁.2.2.1.2 hW_sub
    have hY₂_ne_P₃ : Y₂ ≠ P₃ := by
      intro heq
      have hW_sub : W ⊆ Y₂ := by
        intro x hxW
        by_cases hxA₁ : x ∈ A₁
        · exact heq ▸ hWA₁P₃ (mem_inter.mpr ⟨hxW, hxA₁⟩)
        · exact hVY₂ (hBV (mem_sdiff.mpr ⟨hW_sub_E hxW, hxA₁⟩))
      exact hY₂.2.2.1.2 hW_sub
    have hdisj := hN W hW_mem Y₁ Y₂ P₃ hY₁ hY₂ hP₃ hY₁₂ hY₁_ne_P₃ hY₂_ne_P₃
    obtain ⟨x, hxB⟩ := hB_ne
    exact Finset.disjoint_left.mp hdisj (hUY₁ (hBU hxB)) (hVY₂ (hBV hxB))
  -- Map `X ↦ X.card` injects `T` into `Icc (B.card + 1) E.card`
  have hinj : Set.InjOn Finset.card (T : Set (Finset α)) := by
    intro U hU V hV hcard
    rcases hchain U hU V hV with hUV | hVU
    · exact Finset.eq_of_subset_of_card_le hUV (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le hVU (le_of_eq hcard)).symm
  have himg : T.image Finset.card ⊆ Finset.Icc (B.card + 1) E.card := by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨X, hXT, rfl⟩ := hk
    rw [mem_Icc]
    have hBX : B ⊂ X := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub X hXT, ?_⟩
      intro heq
      obtain ⟨x, hx⟩ := (mem_filter.mp hXT).2.1
      rw [mem_inter] at hx
      have hxB : x ∈ B := heq ▸ hx.1
      exact (mem_sdiff.mp hxB).2 hx.2
    exact ⟨Finset.card_lt_card hBX, Finset.card_le_card (hsub X (mem_filter.mp hXT).1)⟩
  have hcard_T : T.card ≤ (Finset.Icc (B.card + 1) E.card).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hcard_Icc : (Finset.Icc (B.card + 1) E.card).card = A₁.card := by
    rw [Nat.card_Icc]
    have hBA : B.card + A₁.card = E.card := Finset.card_sdiff_add_card_eq_card hA₁_ssub.1
    omega
  omega

/-- Partition identity for `F` relative to `A₁ ⊂ E` and `B = E \ A₁`:
    `F.card ≤ (restrict F A₁).card + (restrict F B).card + T.card`. -/
lemma card_le_partition_three {F : Finset (Finset α)} {E A₁ : Finset α}
    (hsub : ∀ X ∈ F, X ⊆ E) :
    let B := E \ A₁
    let T := F.filter (fun X => (X ∩ A₁).Nonempty ∧ (X ∩ B).Nonempty)
    F.card ≤ (restrict F A₁).card + (restrict F B).card + T.card := by
  intro B T
  have hcov : F ⊆ restrict F A₁ ∪ restrict F B ∪ T := by
    intro X hX
    rw [mem_union, mem_union, mem_restrict, mem_restrict, mem_filter]
    by_cases h1 : X ⊆ A₁
    · exact Or.inl (Or.inl ⟨hX, h1⟩)
    · by_cases h2 : X ⊆ B
      · exact Or.inl (Or.inr ⟨hX, h2⟩)
      · right
        refine ⟨hX, ?_, ?_⟩
        · obtain ⟨x, hxX, hxB⟩ := Finset.not_subset.mp h2
          have hxE : x ∈ E := hsub X hX hxX
          have hxA₁ : x ∈ A₁ := by
            by_contra h
            exact hxB (mem_sdiff.mpr ⟨hxE, h⟩)
          exact ⟨x, mem_inter.mpr ⟨hxX, hxA₁⟩⟩
        · obtain ⟨x, hxX, hxA₁⟩ := Finset.not_subset.mp h1
          exact ⟨x, mem_inter.mpr ⟨hxX, mem_sdiff.mpr ⟨hsub X hX hxX, hxA₁⟩⟩⟩
  calc F.card ≤ (restrict F A₁ ∪ restrict F B ∪ T).card := Finset.card_le_card hcov
    _ ≤ (restrict F A₁ ∪ restrict F B).card + T.card := Finset.card_union_le _ _
    _ ≤ (restrict F A₁).card + (restrict F B).card + T.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- **Set-family bound  (Core Set-Family Theorem):**
    Every intersecting-closed family `F` of nonempty subsets of `E` satisfying `NoThirdPred F`
    has `2 * F.card ≤ E.card * (E.card + 1)`. -/
theorem no_third_pred_two_mul_card_le :
    ∀ (m : ℕ) (E : Finset α) (F : Finset (Finset α)),
      E.card = m →
      IsIntersectingClosed F →
      NoThirdPred F →
      (∀ X ∈ F, X ⊆ E) →
      2 * F.card ≤ m * (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E F hEm hF hN hsub
    by_cases hE_mem : E ∈ F
    · -- Case B: `E ∈ F`
      set P := F.filter (fun A => Covers F A E)
      by_cases hP_disj : (P : Set (Finset α)).PairwiseDisjoint id
      · -- Subcase B1: maximal proper subsets of `E` are pairwise disjoint
        have hF_cov : F ⊆ insert E (P.biUnion (fun A => restrict F A)) := by
          intro X hX
          rw [mem_insert, mem_biUnion]
          by_cases hXE : X = E
          · exact Or.inl hXE
          · right
            have hX_ssub : X ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hsub X hX, hXE⟩
            obtain ⟨A, hXA, hAE⟩ := exists_cover_between hX hE_mem hX_ssub
            exact ⟨A, mem_filter.mpr ⟨hAE.1, hAE⟩, mem_restrict.mpr ⟨hX, hXA⟩⟩
        have hcard_le : F.card ≤ 1 + ∑ A ∈ P, (restrict F A).card := by
          calc F.card ≤ (insert E (P.biUnion (fun A => restrict F A))).card :=
                Finset.card_le_card hF_cov
            _ ≤ 1 + (P.biUnion (fun A => restrict F A)).card := by
                have := Finset.card_insert_le E (P.biUnion (fun A => restrict F A))
                omega
            _ ≤ 1 + ∑ A ∈ P, (restrict F A).card :=
                Nat.add_le_add_left Finset.card_biUnion_le 1
        have hsum_A : ∑ A ∈ P, 2 * (restrict F A).card ≤ ∑ A ∈ P, A.card * (A.card + 1) := by
          apply Finset.sum_le_sum
          intro A hA
          have hAE : Covers F A E := (mem_filter.mp hA).2
          have hAlt : A.card < m := hEm ▸ Finset.card_lt_card hAE.2.2.1
          exact ih A.card hAlt A (restrict F A) rfl
            (isIntersectingClosed_restrict hF A) (noThirdPred_restrict hN A)
            (fun X hX => (mem_restrict.mp hX).2)
        have hsum_card : ∑ A ∈ P, A.card ≤ m :=
          hEm ▸ sum_card_le_of_pairwiseDisjoint hP_disj (fun A hA => (mem_filter.mp hA).2.2.2.1.1)
        by_cases hP2 : 2 ≤ P.card
        · have hpos : ∀ A ∈ P, 1 ≤ A.card := fun A hA =>
            Finset.card_pos.mpr (hF.nonempty A (mem_filter.mp hA).1)
          have h2 := sum_mul_succ_add_two_le P Finset.card hP2 hpos
          have hmono : (∑ A ∈ P, A.card) * ((∑ A ∈ P, A.card) + 1) ≤ m * (m + 1) :=
            Nat.mul_le_mul hsum_card (Nat.add_le_add_right hsum_card 1)
          rw [← Finset.mul_sum] at hsum_A
          omega
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : P.card < 2)) with hP0 | hP1
          · have hPe : P = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hPe, Finset.sum_empty] at hcard_le
            have hm1 : 1 ≤ m := hEm ▸ Finset.card_pos.mpr (hF.nonempty E hE_mem)
            nlinarith
          · obtain ⟨A, hPA⟩ := Finset.card_eq_one.mp hP1
            have hA_memP : A ∈ P := hPA ▸ Finset.mem_singleton_self A
            have hAE : Covers F A E := (mem_filter.mp hA_memP).2
            have hAlt : A.card + 1 ≤ m := hEm ▸ Finset.card_lt_card hAE.2.2.1
            simp only [hPA, Finset.sum_singleton] at hcard_le hsum_A
            nlinarith
      · -- Subcase B2: there exist distinct `A₁, A₂ ∈ P` that intersect
        simp only [Set.PairwiseDisjoint, Set.Pairwise, mem_coe, Function.onFun, id] at hP_disj
        push Not at hP_disj
        obtain ⟨A₁, hA₁P, _, _, _, _⟩ := hP_disj
        have hA₁ : Covers F A₁ E := (mem_filter.mp hA₁P).2
        set B := E \ A₁
        have hpart := card_le_partition_three hsub (A₁ := A₁)
        have hT := crossing_chain_card_le hF hN hsub hA₁
        have hA₁_lt : A₁.card < m := hEm ▸ Finset.card_lt_card hA₁.2.2.1
        have hA₁_pos : 1 ≤ A₁.card := Finset.card_pos.mpr (hF.nonempty A₁ hA₁.1)
        have hB_add : B.card + A₁.card = m := hEm ▸ Finset.card_sdiff_add_card_eq_card hA₁.2.2.1.1
        have hB_pos : 1 ≤ B.card := by omega
        have hB_lt : B.card < m := by omega
        have h1 := ih A₁.card hA₁_lt A₁ (restrict F A₁) rfl
          (isIntersectingClosed_restrict hF A₁) (noThirdPred_restrict hN A₁)
          (fun X hX => (mem_restrict.mp hX).2)
        have h2 := ih B.card hB_lt B (restrict F B) rfl
          (isIntersectingClosed_restrict hF B) (noThirdPred_restrict hN B)
          (fun X hX => (mem_restrict.mp hX).2)
        dsimp only at hpart hT
        nlinarith
    · -- Case A: `E ∉ F`
      set Max := F.filter (fun M => ∀ Z ∈ F, M ⊆ Z → Z = M)
      have hdisj : (Max : Set (Finset α)).PairwiseDisjoint id := maximal_pairwise_disjoint hF
      have hcov : F ⊆ Max.biUnion (fun M => restrict F M) := by
        intro X hX
        rw [mem_biUnion]
        obtain ⟨M, hM, hXM, hMmax⟩ := exists_maximal_superset hX
        exact ⟨M, mem_filter.mpr ⟨hM, hMmax⟩, mem_restrict.mpr ⟨hX, hXM⟩⟩
      have hcard_le : F.card ≤ ∑ M ∈ Max, (restrict F M).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have hsum_M : ∑ M ∈ Max, 2 * (restrict F M).card ≤ ∑ M ∈ Max, M.card * (M.card + 1) := by
        apply Finset.sum_le_sum
        intro M hM
        have hM_mem : M ∈ F := (mem_filter.mp hM).1
        have hM_ne : M ≠ E := fun h => hE_mem (h ▸ hM_mem)
        have hM_lt : M.card < m := hEm ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub M hM_mem, hM_ne⟩)
        exact ih M.card hM_lt M (restrict F M) rfl
          (isIntersectingClosed_restrict hF M) (noThirdPred_restrict hN M)
          (fun X hX => (mem_restrict.mp hX).2)
      have hsum_card : ∑ M ∈ Max, M.card ≤ m :=
        hEm ▸ sum_card_le_of_pairwiseDisjoint hdisj (fun M hM => hsub M (mem_filter.mp hM).1)
      have hquad := sum_mul_succ_le Max Finset.card
      have hmono : (∑ M ∈ Max, M.card) * ((∑ M ∈ Max, M.card) + 1) ≤ m * (m + 1) :=
        Nat.mul_le_mul hsum_card (Nat.add_le_add_right hsum_card 1)
      rw [← Finset.mul_sum] at hsum_M
      omega

theorem no_third_pred_card_le {E : Finset α} {F : Finset (Finset α)}
    (hF : IsIntersectingClosed F) (hN : NoThirdPred F) (hsub : ∀ X ∈ F, X ⊆ E) :
    F.card ≤ E.card * (E.card + 1) / 2 := by
  have h := no_third_pred_two_mul_card_le E.card E F rfl hF hN hsub
  omega

/-- **Set-family bound b (Sharp Stability Bound for Half 1):**
    If `|E| = m ≥ 3` and `F` contains at most one subset of size `m - 1`, then
    `2 * F.card ≤ m * (m - 1) + 4`, i.e., `F.card ≤ m * (m - 1) / 2 + 2`. -/
theorem no_third_pred_stability_two_mul_le {E : Finset α} {F : Finset (Finset α)}
    (hF : IsIntersectingClosed F) (hN : NoThirdPred F) (hsub : ∀ X ∈ F, X ⊆ E)
    (hm : 3 ≤ E.card)
    (hone : (F.filter (fun A => A.card = E.card - 1)).card ≤ 1) :
    2 * F.card ≤ E.card * (E.card - 1) + 4 := by
  set m := E.card
  by_cases hE_mem : E ∈ F
  · set P := F.filter (fun A => Covers F A E)
    by_cases hP_disj : (P : Set (Finset α)).PairwiseDisjoint id
    · have hF_cov : F ⊆ insert E (P.biUnion (fun A => restrict F A)) := by
        intro X hX
        rw [mem_insert, mem_biUnion]
        by_cases hXE : X = E
        · exact Or.inl hXE
        · right
          obtain ⟨A, hXA, hAE⟩ := exists_cover_between hX hE_mem
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub X hX, hXE⟩)
          exact ⟨A, mem_filter.mpr ⟨hAE.1, hAE⟩, mem_restrict.mpr ⟨hX, hXA⟩⟩
      have hcard_le : F.card ≤ 1 + ∑ A ∈ P, (restrict F A).card := by
        calc F.card ≤ (insert E (P.biUnion (fun A => restrict F A))).card :=
              Finset.card_le_card hF_cov
          _ ≤ 1 + (P.biUnion (fun A => restrict F A)).card := by
              have := Finset.card_insert_le E (P.biUnion (fun A => restrict F A))
              omega
          _ ≤ 1 + ∑ A ∈ P, (restrict F A).card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
      have hsum_A : ∑ A ∈ P, 2 * (restrict F A).card ≤ ∑ A ∈ P, A.card * (A.card + 1) := by
        apply Finset.sum_le_sum
        intro A hA
        exact no_third_pred_two_mul_card_le A.card A (restrict F A) rfl
          (isIntersectingClosed_restrict hF A) (noThirdPred_restrict hN A)
          (fun X hX => (mem_restrict.mp hX).2)
      have hsum_card : ∑ A ∈ P, A.card ≤ m :=
        sum_card_le_of_pairwiseDisjoint hP_disj (fun A hA => (mem_filter.mp hA).2.2.2.1.1)
      rw [← Finset.mul_sum] at hsum_A
      by_cases hP2 : 2 ≤ P.card
      · have hpos : ∀ A ∈ P, 1 ≤ A.card := fun A hA =>
          Finset.card_pos.mpr (hF.nonempty A (mem_filter.mp hA).1)
        have h2 := sum_mul_succ_le_of_two_parts P Finset.card hP2 hpos hsum_card
        omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : P.card < 2)) with hP0 | hP1
        · have hPe : P = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hPe, Finset.sum_empty] at hcard_le
          have : 6 ≤ m * (m - 1) := by
            have : 2 ≤ m - 1 := by omega
            nlinarith
          omega
        · obtain ⟨A, hPA⟩ := Finset.card_eq_one.mp hP1
          have hA_memP : A ∈ P := hPA ▸ Finset.mem_singleton_self A
          have hAE : Covers F A E := (mem_filter.mp hA_memP).2
          have hAle : A.card ≤ m - 1 := by
            have := Finset.card_lt_card hAE.2.2.1; omega
          simp only [hPA, Finset.sum_singleton] at hcard_le hsum_A
          have hmono : A.card * (A.card + 1) ≤ (m - 1) * m :=
            Nat.mul_le_mul hAle (by omega)
          have hcomm : (m - 1) * m = m * (m - 1) := Nat.mul_comm _ _
          omega
    · -- Subcase B2: distinct intersecting `A₁, A₂ ∈ P`
      simp only [Set.PairwiseDisjoint, Set.Pairwise, mem_coe, Function.onFun, id] at hP_disj
      push Not at hP_disj
      obtain ⟨A₁, hA₁P, A₂, hA₂P, hne12, _⟩ := hP_disj
      have hex_small : ∃ A ∈ P, A.card ≤ m - 2 := by
        by_contra hall
        push Not at hall
        have h1 : A₁.card = m - 1 := by
          have := hall A₁ hA₁P
          have hlt := Finset.card_lt_card (mem_filter.mp hA₁P).2.2.2.1
          omega
        have h2 : A₂.card = m - 1 := by
          have := hall A₂ hA₂P
          have hlt := Finset.card_lt_card (mem_filter.mp hA₂P).2.2.2.1
          omega
        have hsub2 : ({A₁, A₂} : Finset (Finset α)) ⊆ F.filter (fun A => A.card = m - 1) := by
          intro X hX
          rw [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp hA₁P).1, h1⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hA₂P).1, h2⟩
        have hc2 : 2 ≤ (F.filter (fun A => A.card = m - 1)).card := by
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair hne12] at this
          exact this
        omega
      obtain ⟨A, hAP, hA_le⟩ := hex_small
      have hA : Covers F A E := (mem_filter.mp hAP).2
      have hpart := card_le_partition_three hsub (A₁ := A)
      have hT := crossing_chain_card_le hF hN hsub hA
      have h1 := no_third_pred_two_mul_card_le A.card A (restrict F A) rfl
        (isIntersectingClosed_restrict hF A) (noThirdPred_restrict hN A)
        (fun X hX => (mem_restrict.mp hX).2)
      have h2 := no_third_pred_two_mul_card_le (E \ A).card (E \ A) (restrict F (E \ A)) rfl
        (isIntersectingClosed_restrict hF (E \ A)) (noThirdPred_restrict hN (E \ A))
        (fun X hX => (mem_restrict.mp hX).2)
      dsimp only at hpart hT
      have hBA : (E \ A).card + A.card = m := Finset.card_sdiff_add_card_eq_card hA.2.2.1.1
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr (hF.nonempty A hA.1)
      have hB_ge2 : 2 ≤ (E \ A).card := by omega
      have hfinal : A.card * (A.card + 1) + (E \ A).card * ((E \ A).card + 1) + 2 * A.card ≤
          m * (m - 1) + 4 := by
        zify [show 1 ≤ m by omega]
        nlinarith
      omega
  · -- Case A: `E ∉ F`
    set Max := F.filter (fun M => ∀ Z ∈ F, M ⊆ Z → Z = M)
    have hdisj : (Max : Set (Finset α)).PairwiseDisjoint id := maximal_pairwise_disjoint hF
    have hcov : F ⊆ Max.biUnion (fun M => restrict F M) := by
      intro X hX
      rw [mem_biUnion]
      obtain ⟨M, hM, hXM, hMmax⟩ := exists_maximal_superset hX
      exact ⟨M, mem_filter.mpr ⟨hM, hMmax⟩, mem_restrict.mpr ⟨hX, hXM⟩⟩
    have hcard_le : F.card ≤ ∑ M ∈ Max, (restrict F M).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hsum_M : ∑ M ∈ Max, 2 * (restrict F M).card ≤ ∑ M ∈ Max, M.card * (M.card + 1) := by
      apply Finset.sum_le_sum
      intro M hM
      exact no_third_pred_two_mul_card_le M.card M (restrict F M) rfl
        (isIntersectingClosed_restrict hF M) (noThirdPred_restrict hN M)
        (fun X hX => (mem_restrict.mp hX).2)
    have hsum_card : ∑ M ∈ Max, M.card ≤ m :=
      sum_card_le_of_pairwiseDisjoint hdisj (fun M hM => hsub M (mem_filter.mp hM).1)
    rw [← Finset.mul_sum] at hsum_M
    by_cases hM2 : 2 ≤ Max.card
    · have hpos : ∀ M ∈ Max, 1 ≤ M.card := fun M hM =>
        Finset.card_pos.mpr (hF.nonempty M (mem_filter.mp hM).1)
      have h2 := sum_mul_succ_le_of_two_parts Max Finset.card hM2 hpos hsum_card
      omega
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : Max.card < 2)) with hM0 | hM1
      · have hMe : Max = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hMe, Finset.sum_empty] at hcard_le
        omega
      · obtain ⟨M, hMM⟩ := Finset.card_eq_one.mp hM1
        have hM_memMax : M ∈ Max := hMM ▸ Finset.mem_singleton_self M
        have hM_mem : M ∈ F := (mem_filter.mp hM_memMax).1
        have hM_ne : M ≠ E := fun h => hE_mem (h ▸ hM_mem)
        have hM_lt : M.card < m := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub M hM_mem, hM_ne⟩)
        simp only [hMM, Finset.sum_singleton] at hcard_le hsum_M
        have hmono : M.card * (M.card + 1) ≤ (m - 1) * m :=
          Nat.mul_le_mul (by omega) (by omega)
        have hcomm : (m - 1) * m = m * (m - 1) := Nat.mul_comm _ _
        omega

theorem no_third_pred_stability_le {E : Finset α} {F : Finset (Finset α)}
    (hF : IsIntersectingClosed F) (hN : NoThirdPred F) (hsub : ∀ X ∈ F, X ⊆ E)
    (hm : 3 ≤ E.card)
    (hone : (F.filter (fun A => A.card = E.card - 1)).card ≤ 1) :
    F.card ≤ E.card * (E.card - 1) / 2 + 2 := by
  have h := no_third_pred_stability_two_mul_le hF hN hsub hm hone
  omega

/-- Arithmetic lemma for Half 2 cap bound: if `f i ≤ n - 3` and `∑ f i ≤ n - 1` (`n ≥ 3`),
    then `∑ f i * (f i + 1) ≤ (n - 1) * (n - 2)`. -/
lemma sum_mul_succ_capped_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hn : 3 ≤ n) (hcap : ∀ i ∈ s, f i ≤ n - 3) (hsum : ∑ i ∈ s, f i ≤ n - 1) :
    ∑ i ∈ s, f i * (f i + 1) ≤ (n - 1) * (n - 2) := by
  calc ∑ i ∈ s, f i * (f i + 1)
      ≤ ∑ i ∈ s, f i * (n - 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have := hcap i hi
        exact Nat.mul_le_mul_left (f i) (by omega)
    _ = (∑ i ∈ s, f i) * (n - 2) := (Finset.sum_mul s f (n - 2)).symm
    _ ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right (n - 2) hsum

/-- **Set-family bound c (Half 2 Cap Bound for Sharp Stability):**
    Let `G` be an intersecting-closed `NoThirdPred` family on `E` with `E.card = n - 1` (`n ≥ 3`).
    If every element of `G` has size `≤ n - 2`, and whenever `G` has an element of size `n - 2`
    it is the unique maximal element of `G`, then `G.card ≤ (n - 1) * (n - 2) / 2`. -/
theorem no_third_pred_cap_le {E : Finset α} {G : Finset (Finset α)} {n : ℕ}
    (hn : 3 ≤ n) (hEn : E.card = n - 1)
    (hG : IsIntersectingClosed G) (hN : NoThirdPred G) (hsub : ∀ U ∈ G, U ⊆ E)
    (hsize : ∀ U ∈ G, U.card ≤ n - 2)
    (huniq : ∀ M ∈ G, M.card = n - 2 → ∀ U ∈ G, U ⊆ M) :
    G.card ≤ (n - 1) * (n - 2) / 2 := by
  by_cases hex : ∃ M ∈ G, M.card = n - 2
  · obtain ⟨M, hM, hMcard⟩ := hex
    have h2 := no_third_pred_two_mul_card_le M.card M G rfl hG hN (huniq M hM hMcard)
    rw [hMcard] at h2
    have hcomm : (n - 2) * (n - 2 + 1) = (n - 1) * (n - 2) := by
      have : n - 2 + 1 = n - 1 := by omega
      rw [this, Nat.mul_comm]
    omega
  · push Not at hex
    have hcap : ∀ U ∈ G, U.card ≤ n - 3 := fun U hU => by
      have h1 := hsize U hU
      have h2 := hex U hU
      omega
    set Max := G.filter (fun M => ∀ Z ∈ G, M ⊆ Z → Z = M)
    have hdisj : (Max : Set (Finset α)).PairwiseDisjoint id := maximal_pairwise_disjoint hG
    have hcov : G ⊆ Max.biUnion (fun M => restrict G M) := by
      intro X hX
      rw [mem_biUnion]
      obtain ⟨M, hM, hXM, hMmax⟩ := exists_maximal_superset hX
      exact ⟨M, mem_filter.mpr ⟨hM, hMmax⟩, mem_restrict.mpr ⟨hX, hXM⟩⟩
    have hcard_le : G.card ≤ ∑ M ∈ Max, (restrict G M).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hsum_M : ∑ M ∈ Max, 2 * (restrict G M).card ≤ ∑ M ∈ Max, M.card * (M.card + 1) := by
      apply Finset.sum_le_sum
      intro M hM
      exact no_third_pred_two_mul_card_le M.card M (restrict G M) rfl
        (isIntersectingClosed_restrict hG M) (noThirdPred_restrict hN M)
        (fun X hX => (mem_restrict.mp hX).2)
    have hsum_card : ∑ M ∈ Max, M.card ≤ n - 1 :=
      hEn ▸ sum_card_le_of_pairwiseDisjoint hdisj (fun M hM => hsub M (mem_filter.mp hM).1)
    have hcapM : ∀ M ∈ Max, M.card ≤ n - 3 := fun M hM => hcap M (mem_filter.mp hM).1
    have hbound := sum_mul_succ_capped_le Max Finset.card hn hcapM hsum_card
    rw [← Finset.mul_sum] at hsum_M
    omega

/-- Counterexample. bounding immediate successors by `≤ 2` does not suffice.
    The Boolean family `2^{[3]} \ {∅}` is intersecting-closed and every element has at most
    2 immediate successors, yet its cardinality is `7 > 6 = 3 * 4 / 2`. -/
theorem two_succ_counterexample :
    let F : Finset (Finset (Fin 3)) := Finset.univ.filter Finset.Nonempty
    IsIntersectingClosed F ∧
    (∀ Y ∈ F, (F.filter (Covers F Y)).card ≤ 2) ∧
    F.card = 7 ∧
    F.card > 3 * (3 + 1) / 2 := by
  intro F
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun X hX => (mem_filter.mp hX).2, fun X _ Y _ hne => mem_filter.mpr ⟨mem_univ _, hne⟩,
      fun X hX Y _ _ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hX).2.mono subset_union_left⟩⟩
  · intro Y hY
    have hsub : F.filter (Covers F Y) ⊆ (Finset.univ \ Y).image (fun a => insert a Y) := by
      intro X hX
      rw [mem_filter] at hX
      rcases hX.2 with ⟨_, _, hYX, hmax⟩
      obtain ⟨a, haX, haY⟩ := Finset.exists_of_ssubset hYX
      have hsub_ins : insert a Y ⊆ X := Finset.insert_subset haX hYX.1
      have hins_mem : insert a Y ∈ F :=
        mem_filter.mpr ⟨mem_univ _, Finset.insert_nonempty a Y⟩
      have hY_ssub_ins : Y ⊂ insert a Y := Finset.ssubset_insert haY
      have heq : insert a Y = X := by
        by_contra hne
        exact hmax (insert a Y) hins_mem hY_ssub_ins
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ins, hne⟩)
      rw [mem_image]
      exact ⟨a, mem_sdiff.mpr ⟨mem_univ a, haY⟩, heq⟩
    have h1 : (F.filter (Covers F Y)).card ≤ (Finset.univ \ Y).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hY_pos : 1 ≤ Y.card := Finset.card_pos.mpr (mem_filter.mp hY).2
    have h2 : (Finset.univ \ Y).card + Y.card = 3 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    omega
  · decide
  · decide

end SetFamily

section ArithmeticAndAlgebra

/-- Helper: `2 ∣ m * (m + 1)`. -/
lemma two_dvd_mul_succ (m : ℕ) : 2 ∣ m * (m + 1) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (2 * r + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (r + 1), by ring⟩

/-- Blocking-set assembly: `n(n+1)/2 + n(n-1)/2 = n²`. -/
theorem c2_ring_sum (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  rcases n with _ | k
  · simp
  · have h1 : 2 ∣ (k + 1) * (k + 2) := two_dvd_mul_succ (k + 1)
    have h2 : 2 ∣ k * (k + 1) := two_dvd_mul_succ k
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, Nat.mul_comm (k + 1) k, ha, hb]
    have hda : 2 * a / 2 = a := Nat.mul_div_right a (by decide)
    have hdb : 2 * b / 2 = b := Nat.mul_div_right b (by decide)
    rw [hda, hdb]
    have hsum : 2 * (a + b) = 2 * (k + 1) ^ 2 := by linarith [show (k + 1) * (k + 2) + k * (k + 1) = 2 * (k + 1) ^ 2 by ring]
    omega

/-- Blocking-set sharp stability assembly: for `n ≥ 3`,
    `(n(n-1)/2 + 2) + (n-1)(n-2)/2 = n² - 2n + 3`. -/
theorem c2_stability_sum {n : ℕ} (hn : 3 ≤ n) :
    (n * (n - 1) / 2 + 2) + (n - 1) * (n - 2) / 2 = n ^ 2 - 2 * n + 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub1 : 3 + k - 1 = 2 + k := by omega
  have hsub2 : 3 + k - 2 = 1 + k := by omega
  rw [hsub1, hsub2]
  obtain ⟨a, ha⟩ := two_dvd_mul_succ (2 + k)
  obtain ⟨b, hb⟩ := two_dvd_mul_succ (1 + k)
  have ha' : (3 + k) * (2 + k) = 2 * a := by linarith [show (3 + k) * (2 + k) = (2 + k) * (2 + k + 1) by ring]
  have hb' : (2 + k) * (1 + k) = 2 * b := by linarith [show (2 + k) * (1 + k) = (1 + k) * (1 + k + 1) by ring]
  rw [ha', hb', Nat.mul_div_right a (by decide), Nat.mul_div_right b (by decide)]
  have hsq : 2 * (3 + k) ≤ (3 + k) ^ 2 := by nlinarith
  zify [hsq]
  linarith [show ((3 + k : ℤ) * (2 + k) + (2 + k) * (1 + k) + 4) =
      2 * ((3 + k) ^ 2 - 2 * (3 + k) + 3) by ring]

theorem c2_stability_lt_ring {n : ℕ} (hn : 3 ≤ n) : n ^ 2 - 2 * n + 3 < n ^ 2 := by
  have : 2 * n ≤ n ^ 2 := by nlinarith
  omega

theorem c2_missing_biclique_le_stability {n : ℕ} (hn : 3 ≤ n) :
    n * (n + 1) / 2 ≤ n ^ 2 - 2 * n + 3 := by
  have h1 : 2 * (n ^ 2 - 2 * n + 3) ≥ n * (n + 1) := by
    zify [show 2 * n ≤ n ^ 2 by nlinarith]
    nlinarith
  omega

/-- Split supermultiplicativity of the ring percolation profile `2x - x²`. -/
theorem ring_supermultiplicative {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    2 * x * y - (x * y) ^ 2 < (2 * x - x ^ 2) * (2 * y - y ^ 2) := by
  have hid : (2 * x - x ^ 2) * (2 * y - y ^ 2) - (2 * x * y - (x * y) ^ 2) =
      2 * x * y * (1 - x) * (1 - y) := by ring
  have hpos : 0 < 2 * x * y * (1 - x) * (1 - y) := by
    have : 0 < 1 - x := by linarith
    have : 0 < 1 - y := by linarith
    positivity
  linarith

/-- Split single-row subset induction inequality (uses only `a₁₂ ≤ a`). -/
theorem balanced_split_subset_step {q p₁ p₂ a b a₁₂ : ℝ} {n : ℕ}
    (hq0 : 0 ≤ q) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (ha : p₁ * q ^ (n - 1) ≤ a) (hb : q ^ n ≤ b) (ha₁₂ : a₁₂ ≤ a) (hn : 1 ≤ n) :
    (p₁ + p₂ - p₁ * p₂) * q ^ n ≤ q * a + p₂ * b - q * p₂ * a₁₂ := by
  have h1 : q * (1 - p₂) * a + p₂ * b ≤ q * a + p₂ * b - q * p₂ * a₁₂ := by
    have : q * p₂ * a₁₂ ≤ q * p₂ * a := mul_le_mul_of_nonneg_left ha₁₂ (mul_nonneg hq0 hp₂0)
    linarith
  have hpow : q * q ^ (n - 1) = q ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have h2 : (p₁ + p₂ - p₁ * p₂) * q ^ n ≤ q * (1 - p₂) * a + p₂ * b := by
    have hq1p2 : 0 ≤ q * (1 - p₂) := mul_nonneg hq0 (by linarith)
    have hstep1 : q * (1 - p₂) * (p₁ * q ^ (n - 1)) ≤ q * (1 - p₂) * a :=
      mul_le_mul_of_nonneg_left ha hq1p2
    have hstep2 : p₂ * q ^ n ≤ p₂ * b := mul_le_mul_of_nonneg_left hb hp₂0
    have hcomb : q * (1 - p₂) * (p₁ * q ^ (n - 1)) + p₂ * q ^ n =
        (p₁ + p₂ - p₁ * p₂) * q ^ n := by
      calc q * (1 - p₂) * (p₁ * q ^ (n - 1)) + p₂ * q ^ n
          = (1 - p₂) * p₁ * (q * q ^ (n - 1)) + p₂ * q ^ n := by ring
        _ = (1 - p₂) * p₁ * q ^ n + p₂ * q ^ n := by rw [hpow]
        _ = (p₁ + p₂ - p₁ * p₂) * q ^ n := by ring
    linarith
  linarith

/-- Split Harris-FKG ring closure identity. -/
theorem balanced_split_ring_closure (q : ℝ) (n : ℕ) :
    q * (2 * q ^ n - q ^ (2 * n)) + q * (1 - q) * q ^ (2 * n) =
      2 * q ^ (n + 1) - q ^ (2 * (n + 1)) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  ring

/-- Split Poisson probability addition law `p_{t₁} + p_{t₂} - p_{t₁} p_{t₂} = p_{t₁+t₂}`. -/
theorem poisson_hit_add {q t₁ t₂ : ℝ} (hq : 0 < 1 - q) :
    (1 - (1 - q) ^ t₁) + (1 - (1 - q) ^ t₂) - (1 - (1 - q) ^ t₁) * (1 - (1 - q) ^ t₂) =
      1 - (1 - q) ^ (t₁ + t₂) := by
  rw [Real.rpow_add hq]
  ring

/-- Poisson chord: `exp(a * c) ≤ 1 + (exp a - 1) * c` for `c ∈ [0, 1]`. -/
theorem exp_mul_le_linear {a c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.exp (a * c) ≤ 1 + (Real.exp a - 1) * c := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
    (show 0 ≤ 1 - c by linarith) hc0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm]
  linarith


theorem poisson_chords {s t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    let q := 1 - Real.exp (-s)
    (t ≤ 1 → q * t ≤ 1 - Real.exp (-s * t)) ∧
    (1 ≤ t → q^2 + (q - q^2) * t ≤ 1 - Real.exp (-s * t)) := by
  intro q
  dsimp [q]
  constructor
  · intro h
    linarith [exp_mul_le_linear (a := -s) ht h]
  · intro h
    have le := exp_mul_le_linear (a := -s) (c := t-1) (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left le (Real.exp_pos (-s)).le
    rw [← Real.exp_add, show -s + -s * (t - 1) = -s * t by ring] at hmul
    linarith

end ArithmeticAndAlgebra

/-- Difference of the two success formulas. Their derivation is in the paper. -/
def splitGap (k m : ℕ) : ℚ :=
  let c := (1/2 : ℚ)^k
  let a := c^2
  let b := (3/4 : ℚ)^k
  let x := (1-a)^2 - (b-a)^2
  let y := (1-2*a)^2 - 2*(b-a)^2 + a
  (2*x^m - y^m) - (2*(1-c)^(2*m) - (1-2*c)^(2*m))

theorem six_draws :
    0 < splitGap 6 2 ∧ 0 < splitGap 6 3 ∧ 0 < splitGap 6 4 ∧ splitGap 6 5 < 0 := by
  norm_num [splitGap]

theorem seven_draws : splitGap 7 2 < 0 := by
  norm_num [splitGap]

end Percolation

#print axioms Percolation.no_third_pred_card_le
#print axioms Percolation.no_third_pred_stability_le
#print axioms Percolation.no_third_pred_cap_le
#print axioms Percolation.two_succ_counterexample
#print axioms Percolation.c2_ring_sum
#print axioms Percolation.c2_stability_sum
#print axioms Percolation.c2_stability_lt_ring
#print axioms Percolation.c2_missing_biclique_le_stability
#print axioms Percolation.ring_supermultiplicative
#print axioms Percolation.balanced_split_subset_step
#print axioms Percolation.balanced_split_ring_closure
#print axioms Percolation.poisson_hit_add
#print axioms Percolation.poisson_chords
#print axioms Percolation.six_draws
#print axioms Percolation.seven_draws
