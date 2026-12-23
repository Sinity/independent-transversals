module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Contracting complete links

The current rows are a set `𝒮` of disjoint sets of `2d` labels, and every label has at most `d`
neighbours. If `d` labels `L` of `A ∈ 𝒮` are adjacent to `d` labels `L'` of `B ∈ 𝒮`, then none of
these labels has another neighbour. So every transversal for the rows after the contraction, where
`(A \ L) ∪ (B \ L')` replaces `A` and `B`, extends to `d` transversals before it.
-/

@[expose] public section

namespace OneFreeRow

open Set

variable {X : Type*}

/-- `𝒮'` arises from `𝒮` by contracting a complete link between two of its sets. -/
def Contracts (E : X → X → Prop) (d : ℕ) (𝒮 𝒮' : Set (Set X)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A ≠ B ∧ ∃ L ⊆ A, ∃ L' ⊆ B, L.ncard = d ∧ L'.ncard = d ∧
    (∀ x ∈ L, ∀ y ∈ L', E x y) ∧ 𝒮' = insert ((A \ L) ∪ (B \ L')) (𝒮 \ {A, B})

/-- The independent sets with exactly one label in each set of `𝒮`. -/
def transversals (E : X → X → Prop) (𝒮 : Set (Set X)) : Set (Set X) :=
  {T | T ⊆ ⋃₀ 𝒮 ∧ (∀ A ∈ 𝒮, ∃ x, T ∩ A = {x}) ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ E x y}

/-- Disjoint sets of `2d` labels. -/
structure IsRows (d : ℕ) (𝒮 : Set (Set X)) : Prop where
  disjoint : 𝒮.PairwiseDisjoint id
  ncard_eq : ∀ A ∈ 𝒮, A.ncard = 2 * d

variable [Finite X] {E : X → X → Prop} {d : ℕ} {𝒮 : Set (Set X)}

omit [Finite X] in
theorem IsRows.eq_of_mem (h : IsRows d 𝒮) {A B : Set X} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) {x : X}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  h.disjoint.elim hA hB (not_disjoint_iff.mpr ⟨x, hxA, hxB⟩)

/-- Two sets of `d` labels with all edges between them have no other neighbours. -/
theorem mem_of_adj {L : Set X} {y z : X} (hdeg : {x | E y x}.ncard ≤ d) (hL : L.ncard = d)
    (hadj : ∀ x ∈ L, E y x) (hz : E y z) : z ∈ L := by
  have h : L = {x | E y x} := eq_of_subset_of_ncard_le hadj (hdeg.trans hL.ge)
  rw [h]; exact hz

section

variable {A B L L' : Set X} (h : IsRows d 𝒮) (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ≠ B)
  (hL : L ⊆ A) (hL' : L' ⊆ B)
include h hA hB hAB hL hL'

omit [Finite X] hL' in
/-- A transversal after the contraction avoids the link. -/
private theorem notMem_link {T : Set X} (hT : T ⊆ ⋃₀ insert ((A \ L) ∪ (B \ L')) (𝒮 \ {A, B}))
    {y : X} (hy : y ∈ T) : y ∉ L := by
  intro hyL
  obtain ⟨D, hD, hyD⟩ := hT hy
  rcases hD with rfl | ⟨hD, hD'⟩
  · rcases hyD with hyD | hyD
    · exact hyD.2 hyL
    · exact hAB (h.eq_of_mem hA hB (hL hyL) hyD.1)
  · exact hD' (.inl (h.eq_of_mem hD hA hyD (hL hyL)))

/-- A transversal that uses a label of `A \ L` can be extended by any label of `L'`. -/
private theorem insert_mem_transversals (hE : ∀ x y, E x y → E y x) (hirr : ∀ x, ¬ E x x)
    (hdeg : ∀ y, {x | E y x}.ncard ≤ d) (hLd : L.ncard = d) (hadj : ∀ x ∈ L, ∀ y ∈ L', E x y)
    {T : Set X} (hT : T ∈ transversals E (insert ((A \ L) ∪ (B \ L')) (𝒮 \ {A, B})))
    (hTA : (T ∩ (A \ L)).Nonempty) {l : X} (hl : l ∈ L') : insert l T ∈ transversals E 𝒮 := by
  obtain ⟨hsub, hone, hind⟩ := hT
  have hTL : ∀ y ∈ T, y ∉ L := fun y hy ↦ notMem_link h hA hB hAB hL hsub hy
  have hTL' : ∀ y ∈ T, y ∉ L' := fun y hy ↦
    notMem_link h hB hA hAB.symm hL' (by rwa [union_comm, pair_comm]) hy
  obtain ⟨x, hx⟩ := hone _ (mem_insert _ _)
  have hx' : ∀ y ∈ T, y ∈ (A \ L) ∪ (B \ L') → y = x := fun y hy hy' ↦ by
    have : y ∈ T ∩ ((A \ L) ∪ (B \ L')) := ⟨hy, hy'⟩
    rwa [hx] at this
  obtain ⟨x', hx'T, hx'A⟩ := hTA
  obtain rfl := hx' x' hx'T (.inl hx'A)
  refine ⟨?_, fun D hD ↦ ?_, ?_⟩
  · rintro y (rfl | hy)
    · exact ⟨B, hB, hL' hl⟩
    · obtain ⟨D, hD, hyD⟩ := hsub hy
      rcases hD with rfl | hD
      · rcases hyD with hyD | hyD
        exacts [⟨A, hA, hyD.1⟩, ⟨B, hB, hyD.1⟩]
      · exact ⟨D, hD.1, hyD⟩
  · by_cases hDA : D = A
    · subst hDA
      refine ⟨x', Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨.inr hx'T, hx'A.1⟩)⟩
      rintro y ⟨rfl | hy, hyD⟩
      · exact absurd (h.eq_of_mem hA hB hyD (hL' hl)) hAB
      · exact hx' y hy (.inl ⟨hyD, hTL y hy⟩)
    by_cases hDB : D = B
    · subst hDB
      refine ⟨l, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨.inl rfl, hL' hl⟩)⟩
      rintro y ⟨rfl | hy, hyD⟩
      · rfl
      · obtain rfl := hx' y hy (.inr ⟨hyD, hTL' y hy⟩)
        exact absurd (h.eq_of_mem hA hB hx'A.1 hyD) hAB
    · obtain ⟨z, hz⟩ := hone D (.inr ⟨hD, by simp [hDA, hDB]⟩)
      refine ⟨z, ?_⟩
      rw [insert_inter_of_notMem fun hlD ↦ hDB (h.eq_of_mem hD hB hlD (hL' hl)), hz]
  · have key : ∀ y ∈ T, ¬ E l y := fun y hy hly ↦
      hTL y hy (mem_of_adj (hdeg l) hLd (fun x hx ↦ hE _ _ (hadj x hx l hl)) hly)
    rintro y (rfl | hy) z (rfl | hz)
    exacts [hirr _, key z hz, fun hyz ↦ key y hy (hE _ _ hyz), hind y hy z hz]

end

/-- The contracted sets are again disjoint sets of `2d` labels. -/
theorem IsRows.contract (h : IsRows d 𝒮) {𝒮' : Set (Set X)} (hc : Contracts E d 𝒮 𝒮') :
    IsRows d 𝒮' := by
  obtain ⟨A, hA, B, hB, hAB, L, hL, L', hL', hLd, hLd', -, rfl⟩ := hc
  have hAB' : Disjoint (A \ L) (B \ L') :=
    (h.disjoint hA hB hAB).mono sdiff_subset sdiff_subset
  constructor
  · refine (h.disjoint.subset sdiff_subset).insert fun D hD _ ↦ ?_
    have hDA : A ≠ D := fun h ↦ hD.2 (.inl h.symm)
    have hDB : B ≠ D := fun h ↦ hD.2 (.inr h.symm)
    exact disjoint_union_left.mpr ⟨(h.disjoint hA hD.1 hDA).mono_left sdiff_subset,
      (h.disjoint hB hD.1 hDB).mono_left sdiff_subset⟩
  · rintro D (rfl | hD)
    · rw [ncard_union_eq hAB', ncard_sdiff hL, ncard_sdiff hL', h.ncard_eq A hA, h.ncard_eq B hB,
        hLd, hLd']
      lia
    · exact h.ncard_eq D hD.1

/-- A contraction reduces the number of rows by one. -/
theorem Contracts.ncard_eq (hd : 0 < d) (h : IsRows d 𝒮) {𝒮' : Set (Set X)}
    (hc : Contracts E d 𝒮 𝒮') : 𝒮.ncard = 𝒮'.ncard + 1 := by
  obtain ⟨A, hA, B, hB, hAB, L, hL, L', hL', hLd, hLd', -, rfl⟩ := hc
  have hC : (A \ L) ∪ (B \ L') ∉ 𝒮 \ {A, B} := by
    intro hC
    have hne : (A \ L).Nonempty := by
      rw [← ncard_pos, ncard_sdiff hL, h.ncard_eq A hA, hLd]; lia
    obtain ⟨x, hx⟩ := hne
    exact hC.2 (.inl (h.eq_of_mem hC.1 hA (.inl hx) hx.1))
  have hsub : ({A, B} : Set (Set X)) ⊆ 𝒮 := insert_subset hA (singleton_subset_iff.mpr hB)
  have h2 := ncard_le_ncard hsub
  rw [ncard_pair hAB] at h2
  rw [ncard_insert_of_notMem hC, ncard_sdiff hsub, ncard_pair hAB]
  lia

/-- **Contracting a complete link** divides the number of transversals by at least `d`. -/
theorem Contracts.mul_ncard_transversals_le (h : IsRows d 𝒮) (hE : ∀ x y, E x y → E y x)
    (hirr : ∀ x, ¬ E x x) (hdeg : ∀ y, {x | E y x}.ncard ≤ d) {𝒮' : Set (Set X)}
    (hc : Contracts E d 𝒮 𝒮') :
    d * (transversals E 𝒮').ncard ≤ (transversals E 𝒮).ncard := by
  classical
  obtain ⟨A, hA, B, hB, hAB, L, hL, L', hL', hLd, hLd', hadj, rfl⟩ := hc
  set 𝒮' := insert ((A \ L) ∪ (B \ L')) (𝒮 \ {A, B}) with h𝒮'
  have hswap : 𝒮' = insert ((B \ L') ∪ (A \ L)) (𝒮 \ {B, A}) := by
    rw [h𝒮', union_comm, pair_comm]
  let e : Fin d ≃ L := (Finite.equivFinOfCardEq hLd).symm
  let e' : Fin d ≃ L' := (Finite.equivFinOfCardEq hLd').symm
  let l : Set X → Fin d → X := fun T i ↦ if (T ∩ (A \ L)).Nonempty then e' i else e i
  have hl : ∀ T i, l T i ∈ L ∪ L' := by
    intro T i
    simp only [l]
    split_ifs
    exacts [.inr (e' i).2, .inl (e i).2]
  have hlinj : ∀ T, Function.Injective (l T) := by
    intro T i j hij
    simp only [l] at hij
    split_ifs at hij
    exacts [e'.injective (Subtype.ext hij), e.injective (Subtype.ext hij)]
  have havoid : ∀ T ∈ transversals E 𝒮', ∀ y ∈ T, y ∉ L ∪ L' := by
    rintro T hT y hy (hyL | hyL)
    · exact notMem_link h hA hB hAB hL hT.1 hy hyL
    · exact notMem_link h hB hA hAB.symm hL' (hswap ▸ hT.1) hy hyL
  have hmap : ∀ p ∈ transversals E 𝒮' ×ˢ (univ : Set (Fin d)),
      insert (l p.1 p.2) p.1 ∈ transversals E 𝒮 := by
    rintro ⟨T, i⟩ ⟨hT, -⟩
    by_cases hTA : (T ∩ (A \ L)).Nonempty
    · simp only [l, ite_eq_left hTA]
      exact insert_mem_transversals h hA hB hAB hL hL' hE hirr hdeg hLd hadj hT hTA (e' i).2
    · simp only [l, ite_eq_right hTA]
      refine insert_mem_transversals h hB hA hAB.symm hL' hL hE hirr hdeg hLd'
        (fun x hx y hy ↦ hE _ _ (hadj y hy x hx)) (hswap ▸ hT) ?_ (e i).2
      obtain ⟨x, hx⟩ := hT.2.1 _ (mem_insert _ _)
      have hx' : x ∈ T ∩ ((A \ L) ∪ (B \ L')) := hx ▸ mem_singleton x
      exact ⟨x, hx'.1, hx'.2.resolve_left fun hxA ↦ hTA ⟨x, hx'.1, hxA⟩⟩
  have hinj : InjOn (fun p : Set X × Fin d ↦ insert (l p.1 p.2) p.1)
      (transversals E 𝒮' ×ˢ univ) := by
    rintro ⟨T, i⟩ ⟨hT, -⟩ ⟨T', j⟩ ⟨hT', -⟩ heq
    simp only at heq hT hT'
    have hback : ∀ T ∈ transversals E 𝒮', ∀ i, insert (l T i) T \ (L ∪ L') = T := by
      intro T hT i
      rw [insert_sdiff_of_mem _ (hl T i)]
      exact sdiff_eq_left.mpr (disjoint_left.mpr (havoid T hT))
    obtain rfl : T = T' := by rw [← hback T hT i, heq, hback T' hT' j]
    have hmem : l T i ∈ insert (l T j) T := heq ▸ mem_insert _ _
    rw [hlinj T (hmem.resolve_right fun hmem ↦ havoid T hT _ hmem (hl T i))]
  have hcard := ncard_le_ncard_of_injOn _ hmap hinj
  rwa [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm] at hcard

end OneFreeRow
