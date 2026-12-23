module

public import OneFreeRow.Contract
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation
import OneFreeRow.FreeRow
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# One free row: contractions, then trees and small components

The free row `F` stays as it is, and complete links between the other rows are contracted. At the
end every component of the graph of the other rows has at most three rows or is a tree. The bound
for this case gives the bound for the original graph, because every contraction divides the number
of transversals by at least `d`.
-/

@[expose] public section

namespace OneFreeRow

open Set

/-- The graph of the current rows. Two rows are joined if there is an edge between them. -/
def rowGraph {X : Type*} (E : X → X → Prop) (𝒮 : Set (Set X)) : SimpleGraph 𝒮 :=
  SimpleGraph.fromRel fun A B ↦ ∃ x ∈ A.1, ∃ y ∈ B.1, E x y

/-- Every component of the graph has at most three vertices or is a tree. -/
def SmallOrTree {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ C : H.ConnectedComponent, C.supp.ncard ≤ 3 ∨ (H.induce C.supp).IsAcyclic

section

variable {X : Type*} [Finite X] {E : X → X → Prop} {d : ℕ}

/-- The theorem without contractions, for sets of labels as rows. -/
private theorem two_mul_pow_le_transversals (hd : 0 < d) (hE : ∀ x y, E x y → E y x)
    (hirr : ∀ x, ¬ E x x) (hdeg : ∀ y, {x | E y x}.ncard ≤ d) {F : Set X} {𝒮 : Set (Set X)}
    (hF : F ∉ 𝒮) (h : IsRows d (insert F 𝒮)) (hcomp : SmallOrTree (rowGraph E 𝒮)) :
    2 * d ^ (𝒮.ncard + 1) ≤ (transversals E (insert F 𝒮)).ncard := by
  classical
  have := Fintype.ofFinite 𝒮
  have hA : ∀ A : 𝒮, A.1 ∈ insert F 𝒮 := fun A ↦ .inr A.2
  let f : Fin (2 * d) ≃ F := (Finite.equivFinOfCardEq (h.ncard_eq F (.inl rfl))).symm
  let e : ∀ A : 𝒮, Fin (2 * d) ≃ A.1 := fun A ↦
    (Finite.equivFinOfCardEq (h.ncard_eq A (hA A))).symm
  have hne : ∀ A : 𝒮, F ≠ A.1 := fun A h ↦ hF (h ▸ A.2)
  have he : ∀ {A B : 𝒮} {v w}, (e A v : X) = e B w → A = B := fun {A B v w} hvw ↦
    Subtype.ext (h.eq_of_mem (hA A) (hA B) (e A v).2 (hvw ▸ (e B w).2))
  have hfe : ∀ {A : 𝒮} {v w}, (f v : X) ≠ e A w := fun {A v w} hvw ↦
    hne A (h.eq_of_mem (.inl rfl) (hA A) (f v).2 (hvw ▸ (e A w).2))
  have hinj : Function.Injective fun q : 𝒮 × Fin (2 * d) ↦ (e q.1 q.2 : X) := by
    rintro ⟨A, v⟩ ⟨B, w⟩ hvw
    obtain rfl : A = B := he hvw
    exact congrArg (Prod.mk A) ((e A).injective (Subtype.ext hvw))
  have hfinj : Function.Injective fun v ↦ (f v : X) :=
    Subtype.val_injective.comp f.injective
  have hbase := two_mul_pow_le_ncard (R := 𝒮) (V := Fin (2 * d)) hd (Fintype.card_fin _)
    (K := fun A v B w ↦ A ≠ B ∧ E (e A v) (e B w)) (c := fun y A v ↦ E (f y) (e A v))
    (fun A v ↦ ?_) (fun y ↦ ?_) (fun h ↦ ⟨h.1.symm, hE _ _ h.2⟩) hcomp
    (fun {A v B w} h ↦ (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨h.1, .inl ⟨_, (e A v).2, _, (e B w).2, h.2⟩⟩)
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hbase
    refine hbase.trans (ncard_le_ncard_of_injOn
      (fun p ↦ insert (f p.1 : X) (range fun A ↦ (e A (p.2 A) : X))) ?_ ?_)
    · rintro ⟨y, x⟩ ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro z (rfl | ⟨A, rfl⟩)
        exacts [⟨F, .inl rfl, (f y).2⟩, ⟨A, hA A, (e A (x A)).2⟩]
      · rintro A (rfl | hA')
        · refine ⟨f y, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨.inl rfl, (f y).2⟩)⟩
          rintro z ⟨rfl | ⟨B, rfl⟩, hz⟩
          · rfl
          · exact absurd (h.eq_of_mem (.inl rfl) (hA B) hz (e B (x B)).2) (hne B)
        · refine ⟨e ⟨A, hA'⟩ (x ⟨A, hA'⟩), Subset.antisymm ?_
            (singleton_subset_iff.mpr ⟨.inr ⟨_, rfl⟩, (e ⟨A, hA'⟩ (x ⟨A, hA'⟩)).2⟩)⟩
          rintro z ⟨rfl | ⟨B, rfl⟩, hz⟩
          · exact absurd (h.eq_of_mem (.inl rfl) (.inr hA') (f y).2 hz) (hne ⟨A, hA'⟩)
          · obtain rfl : B = ⟨A, hA'⟩ :=
              Subtype.ext (h.eq_of_mem (hA B) (.inr hA') (e B (x B)).2 hz)
            rfl
      · rintro z (rfl | ⟨A, rfl⟩) w (rfl | ⟨B, rfl⟩) hzw
        · exact hirr _ hzw
        · exact h1 B hzw
        · exact h1 A (hE _ _ hzw)
        · by_cases hAB : A = B
          · subst hAB; exact hirr _ hzw
          · exact h2 A B ⟨hAB, hzw⟩
    · rintro ⟨y, x⟩ - ⟨y', x'⟩ - heq
      simp only at heq
      have hy : y = y' := by
        have : (f y : X) ∈ insert (f y' : X) (range fun A ↦ (e A (x' A) : X)) :=
          heq ▸ mem_insert _ _
        rcases this with hy | ⟨A, hy⟩
        exacts [hfinj hy, absurd hy.symm hfe]
      have hx : x = x' := by
        funext A
        have : (e A (x A) : X) ∈ insert (f y' : X) (range fun A ↦ (e A (x' A) : X)) :=
          heq ▸ mem_insert_of_mem _ ⟨A, rfl⟩
        rcases this with hx | ⟨B, hx⟩
        · exact absurd hx.symm hfe
        · obtain rfl : B = A := he hx
          exact (e B).injective (Subtype.ext hx.symm)
      rw [hy, hx]
  · -- The degree of a label outside the free row.
    refine le_trans ?_ (hdeg (e A v))
    rw [← ncard_image_of_injective _ hinj, ← ncard_image_of_injective _ hfinj,
      ← ncard_union_eq]
    · refine ncard_le_ncard ?_
      rintro z (⟨q, hq, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [hq.2, hE _ _ hy]
    · rw [disjoint_left]
      rintro z ⟨q, -, rfl⟩ ⟨y, -, hy⟩
      exact hfe hy
  · refine le_trans ?_ (hdeg (f y))
    rw [← ncard_image_of_injective _ hinj]
    refine ncard_le_ncard ?_
    rintro z ⟨q, hq, rfl⟩
    exact hq

/-- The theorem for sets of labels as rows. -/
private theorem two_mul_pow_le_transversals_of_contracts (hd : 0 < d)
    (hE : ∀ x y, E x y → E y x) (hirr : ∀ x, ¬ E x x) (hdeg : ∀ y, {x | E y x}.ncard ≤ d)
    {F : Set X} {𝒮 𝒮' : Set (Set X)} (hc : Relation.ReflTransGen (Contracts E d) 𝒮 𝒮')
    (hcomp : SmallOrTree (rowGraph E 𝒮'))
    (hF : F ∉ 𝒮) (h : IsRows d (insert F 𝒮)) :
    2 * d ^ (𝒮.ncard + 1) ≤ (transversals E (insert F 𝒮)).ncard := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact two_mul_pow_le_transversals hd hE hirr hdeg hF h hcomp
  | @head 𝒮 𝒯 hstep _ ih =>
    have h𝒮 : IsRows d 𝒮 :=
      ⟨h.disjoint.subset (subset_insert _ _), fun A hA ↦ h.ncard_eq A (.inr hA)⟩
    have hcard := hstep.ncard_eq hd h𝒮
    -- The same contraction, with the free row present.
    have hstep' : Contracts E d (insert F 𝒮) (insert F 𝒯) := by
      obtain ⟨A, hA, B, hB, hAB, L, hL, L', hL', hLd, hLd', hadj, rfl⟩ := hstep
      refine ⟨A, .inr hA, B, .inr hB, hAB, L, hL, L', hL', hLd, hLd', hadj, ?_⟩
      have hFAB : F ∉ ({A, B} : Set (Set X)) := by
        rintro (rfl | rfl)
        exacts [hF hA, hF hB]
      rw [insert_sdiff_of_notMem _ hFAB, insert_comm]
    have hF𝒯 : F ∉ 𝒯 := by
      obtain ⟨A, hA, B, hB, hAB, L, hL, L', hL', hLd, hLd', -, rfl⟩ := hstep
      rintro (hFC | hF')
      · have hne : (A \ L).Nonempty := by
          rw [← ncard_pos, ncard_sdiff hL, h𝒮.ncard_eq A hA, hLd]; lia
        obtain ⟨x, hx⟩ := hne
        have hxF : x ∈ F := by rw [hFC]; exact .inl hx
        exact hF (h.eq_of_mem (.inl rfl) (.inr hA) hxF hx.1 ▸ hA)
      · exact hF hF'.1
    calc 2 * d ^ (𝒮.ncard + 1) = d * (2 * d ^ (𝒯.ncard + 1)) := by rw [hcard]; ring
      _ ≤ d * (transversals E (insert F 𝒯)).ncard :=
        Nat.mul_le_mul_left d (ih hF𝒯 (h.contract hstep'))
      _ ≤ _ := hstep'.mul_ncard_transversals_le h hE hirr hdeg

end

/-- **One free row.** Every row has `2d` labels, and every label has at most `d` neighbours in the
other rows. Suppose that contracting complete links between the rows other than `r₀` leads to rows
whose graph has only components that are trees or have at most three rows. Then there are at least
`2dⁿ` independent transversals. -/
theorem two_mul_pow_le_of_contracts {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (hL : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (hdeg : ∀ v, {u | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d) (r₀ : R) {𝒮 : Set (Set (Σ r, L r))}
    (hc : Relation.ReflTransGen (Contracts (fun u v ↦ u.1 ≠ v.1 ∧ G.Adj u v) d)
      ((fun r ↦ {v | v.1 = r}) '' {r₀}ᶜ) 𝒮)
    (hcomp : SmallOrTree (rowGraph (fun u v ↦ u.1 ≠ v.1 ∧ G.Adj u v) 𝒮)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  classical
  have : Nonempty R := ⟨r₀⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have hfin : ∀ r, Finite (L r) := fun r ↦ Nat.finite_of_card_ne_zero (by rw [hL]; lia)
  let row : R → Set (Σ r, L r) := fun r ↦ {v | v.1 = r}
  have hrow : ∀ r, (row r).ncard = 2 * d := by
    intro r
    rw [← hL r, ← ncard_univ, ← ncard_image_of_injective _ (sigma_mk_injective (i := r))]
    congr 1
    ext ⟨s, v⟩
    constructor
    · rintro rfl; exact ⟨v, mem_univ v, rfl⟩
    · rintro ⟨w, -, hw⟩; exact congrArg Sigma.fst hw.symm
  have hne : ∀ r, (row r).Nonempty := fun r ↦ by
    rw [← ncard_pos, hrow]; lia
  have hrowinj : Function.Injective row := by
    intro r s hrs
    obtain ⟨v, hv⟩ := hne r
    have hv' : v ∈ row s := hrs ▸ hv
    exact Eq.trans (Eq.symm hv) hv'
  have hins : insert (row r₀) (row '' {r₀}ᶜ) = range row := by
    rw [← image_insert_eq, insert_eq, union_compl_self, image_univ]
  have hF : row r₀ ∉ row '' {r₀}ᶜ := by
    rintro ⟨r, hr, h⟩
    exact hr (hrowinj h)
  have hrows : IsRows d (insert (row r₀) (row '' {r₀}ᶜ)) := by
    rw [hins]
    constructor
    · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hrs
      refine disjoint_left.mpr fun v hv hv' ↦ hrs ?_
      rw [show r = s from Eq.trans (Eq.symm hv) hv']
    · rintro _ ⟨r, rfl⟩; exact hrow r
  have hmain := two_mul_pow_le_transversals_of_contracts hd
    (fun u v h ↦ ⟨h.1.symm, h.2.symm⟩) (fun u h ↦ h.1 rfl) hdeg hc hcomp hF hrows
  have hcard : (row '' {r₀}ᶜ).ncard + 1 = Fintype.card R := by
    rw [ncard_image_of_injective _ hrowinj, ← Nat.card_eq_fintype_card,
      ← ncard_add_ncard_compl {r₀}, ncard_singleton, add_comm]
  rw [hcard, hins] at hmain
  -- A transversal as a set is the set of labels of a transversal as a function.
  refine hmain.trans ((ncard_le_ncard (t := (fun x : ∀ r, L r ↦ range fun r ↦
    (⟨r, x r⟩ : Σ r, L r)) '' {x | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}) ?_).trans
      (ncard_image_le (toFinite _)))
  rintro T ⟨-, hone, hind⟩
  have hex : ∀ r, ∃ v : L r, T ∩ row r = {⟨r, v⟩} := by
    intro r
    obtain ⟨⟨s, v⟩, hv⟩ := hone (row r) ⟨r, rfl⟩
    have hs : (⟨s, v⟩ : Σ r, L r) ∈ T ∩ row r := hv ▸ mem_singleton _
    obtain rfl : s = r := hs.2
    exact ⟨v, hv⟩
  choose x hx using hex
  have hxT : ∀ r, (⟨r, x r⟩ : Σ r, L r) ∈ T := fun r ↦ (hx r ▸ mem_singleton _ :
    (⟨r, x r⟩ : Σ r, L r) ∈ T ∩ row r).1
  refine ⟨x, fun r s hrs hadj ↦ hind _ (hxT r) _ (hxT s) ⟨hrs, hadj⟩, ?_⟩
  refine Subset.antisymm (range_subset_iff.mpr hxT) fun v hv ↦ ?_
  have : v ∈ T ∩ row v.1 := ⟨hv, rfl⟩
  rw [hx] at this
  exact ⟨v.1, this.symm⟩

end OneFreeRow
