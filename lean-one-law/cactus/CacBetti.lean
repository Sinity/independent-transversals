import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# The number of independent cycles of a finite graph

`beta T = |E| + (number of components) - |V|`. It does not increase for subgraphs (`beta_le`) and for
contractions (`beta_contract`).
-/

namespace Cactus
open SimpleGraph

variable {V V' : Type*} [Finite V] [Finite V']

/-- number of independent cycles -/
noncomputable def beta (T : SimpleGraph V) : ℤ :=
  T.edgeSet.ncard + Nat.card T.ConnectedComponent - Nat.card V

omit [Finite V] in
/-- functions that agree on adjacent vertices are defined on components -/
lemma comp_le {T : SimpleGraph V} {X : Type*} [Finite V] {f : V → X} (hf : ∀ x y, T.Adj x y → f x = f y)
    (hs : Function.Surjective f) : Nat.card X ≤ Nat.card T.ConnectedComponent := by
  have hw : ∀ {x y : V} (_ : T.Walk x y), f x = f y := fun p => by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hf _ _ h).trans ih
  refine Nat.card_le_card_of_surjective (ConnectedComponent.lift f fun _ _ p _ => hw p) fun x => ?_
  obtain ⟨v, hv⟩ := hs x
  exact ⟨T.connectedComponentMk v, hv⟩

/-- without the edge `xy` there is at most one more component -/
lemma comp_delete (T : SimpleGraph V) (x y : V) :
    Nat.card (T.deleteEdges {s(x, y)}).ConnectedComponent ≤ Nat.card T.ConnectedComponent + 1 := by
  classical
  set D := T.deleteEdges {s(x, y)} with hD
  have key : ∀ {v w : V} (_ : T.Walk v w), D.Reachable v w ∨ D.Reachable v x ∨ D.Reachable v y := by
    intro v w p
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a b c h _ ih =>
      by_cases he : s(a, b) = s(x, y)
      · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact Or.inr (Or.inl (Reachable.refl _))
        · exact Or.inr (Or.inr (Reachable.refl _))
      · have : D.Reachable a b := Adj.reachable (by rw [hD, deleteEdges_adj]; exact ⟨h, he⟩)
        exact ih.imp this.trans fun h => h.imp this.trans this.trans
  set f : Option T.ConnectedComponent → D.ConnectedComponent := fun o => match o with
    | none => D.connectedComponentMk y
    | some K => if K = T.connectedComponentMk x then D.connectedComponentMk x
        else D.connectedComponentMk K.out with hf
  have fs : Function.Surjective f := by
    intro K
    induction K using ConnectedComponent.ind with
    | _ v =>
      by_cases hy : D.Reachable v y
      · exact ⟨none, (ConnectedComponent.sound hy).symm⟩
      by_cases hx : D.Reachable v x
      · exact ⟨some (T.connectedComponentMk x), by
          simp only [hf, ite_true]; exact (ConnectedComponent.sound hx).symm⟩
      refine ⟨some (T.connectedComponentMk v), ?_⟩
      have e : ∀ w, T.Reachable v w → D.Reachable v w := fun w ⟨p⟩ =>
        (key p).resolve_right fun h => h.elim hx hy
      have h1 : T.connectedComponentMk v ≠ T.connectedComponentMk x := fun h =>
        hx (e x (ConnectedComponent.exact h))
      simp only [hf, h1, ite_false]
      refine ConnectedComponent.sound (e _ ?_).symm
      exact (ConnectedComponent.exact (Quot.out_eq (T.connectedComponentMk v))).symm
  have := Nat.card_le_card_of_surjective f fs
  rwa [Finite.card_option] at this

lemma beta_mono_aux : ∀ (n : ℕ) {T T' : SimpleGraph V}, T' ≤ T → (T.edgeSet \ T'.edgeSet).ncard = n →
    T'.edgeSet.ncard + Nat.card T'.ConnectedComponent
      ≤ T.edgeSet.ncard + Nat.card T.ConnectedComponent := by
  intro n
  induction n with
  | zero =>
    intro T T' h h0
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.diff_eq_empty] at h0
    obtain rfl : T' = T := le_antisymm h (edgeSet_subset_edgeSet.1 h0)
    exact le_rfl
  | succ n ih =>
    intro T T' h h1
    obtain ⟨e, he, he'⟩ : (T.edgeSet \ T'.edgeSet).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), h1]; exact Nat.succ_pos n
    induction e with
    | _ x y =>
      have h2 : T' ≤ T.deleteEdges {s(x, y)} := fun a b hab => by
        rw [deleteEdges_adj]
        refine ⟨h hab, fun h3 => he' ?_⟩
        rw [← show s(a, b) = s(x, y) from h3]; exact hab
      have h3 := ih h2 (by
        have hm : s(x, y) ∈ T.edgeSet \ T'.edgeSet := ⟨he, he'⟩
        rw [edgeSet_deleteEdges, Set.diff_diff_comm, Set.ncard_sdiff_singleton_of_mem hm, h1]
        rfl)
      have h4 := comp_delete T x y
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he] at h3
      have := (Set.ncard_pos (Set.toFinite T.edgeSet)).2 ⟨_, he⟩
      omega

/-- subgraphs do not have more independent cycles -/
theorem beta_le {T : SimpleGraph V} {T' : SimpleGraph V'} (f : V' → V) (hf : Function.Injective f)
    (h : ∀ x y, T'.Adj x y → T.Adj (f x) (f y)) : beta T' ≤ beta T := by
  classical
  set F : V' ↪ V := ⟨f, hf⟩ with hF
  set T₀ := T'.map F with hT₀
  have h1 : T₀ ≤ T := by
    rintro _ _ ⟨-, x, y, hxy, rfl, rfl⟩
    exact h x y hxy
  have h2 := beta_mono_aux _ h1 rfl
  have h3 : T'.edgeSet.ncard = T₀.edgeSet.ncard := by
    rw [hT₀, edgeSet_map, Set.ncard_image_of_injective _ F.sym2Map.injective]
  -- the vertices that are not in the image are components
  have h4 : Nat.card (T'.ConnectedComponent ⊕ {x // x ∉ Set.range f}) ≤ Nat.card T₀.ConnectedComponent := by
    refine comp_le (f := fun x => if hx : x ∈ Set.range f then
      .inl (T'.connectedComponentMk hx.choose) else .inr ⟨x, hx⟩) (fun x y hxy => ?_) ?_
    · obtain ⟨-, a, b, hab, rfl, rfl⟩ := hxy
      have ha : F a ∈ Set.range f := ⟨a, rfl⟩
      have hb : F b ∈ Set.range f := ⟨b, rfl⟩
      simp only [ha, hb, dite_true]
      have e1 : ha.choose = a := hf ha.choose_spec
      have e2 : hb.choose = b := hf hb.choose_spec
      rw [e1, e2]
      exact congrArg _ (ConnectedComponent.sound hab.reachable)
    · rintro (K | ⟨x, hx⟩)
      · induction K using ConnectedComponent.ind with
        | _ v =>
          have hv : f v ∈ Set.range f := ⟨v, rfl⟩
          refine ⟨f v, ?_⟩
          simp only [hv, dite_true]
          rw [show hv.choose = v from hf hv.choose_spec]
      · exact ⟨x, by simp only [hx, dite_false]⟩
  rw [Nat.card_sum] at h4
  have h5 : Nat.card V' + Nat.card {x // x ∉ Set.range f} = Nat.card V := by
    rw [Nat.card_congr (Equiv.ofInjective f hf), ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun x => x ∈ Set.range f)
  unfold beta
  omega

omit [Finite V'] in
/-- contractions do not have more independent cycles -/
theorem beta_contract {T : SimpleGraph V} {T' : SimpleGraph V'} (φ : V → V')
    (surj : Function.Surjective φ) (R : Finset (Sym2 V)) (hR : (R : Set (Sym2 V)) ⊆ T.edgeSet)
    (h1 : ∀ x y, T.Adj x y → φ x = φ y ∨ T'.Adj (φ x) (φ y))
    (h2 : ∀ x' y', T'.Adj x' y' → ∃ x y, T.Adj x y ∧ s(x, y) ∉ R ∧ φ x = x' ∧ φ y = y')
    (h3 : Nat.card V ≤ Nat.card V' + R.card) : beta T' ≤ beta T := by
  have c : Nat.card T'.ConnectedComponent ≤ Nat.card T.ConnectedComponent := by
    refine comp_le (f := fun x => T'.connectedComponentMk (φ x)) (fun x y h => ?_) fun K => ?_
    · rcases h1 x y h with h | h
      · exact congrArg _ h
      · exact ConnectedComponent.sound h.reachable
    · induction K using ConnectedComponent.ind with
      | _ v => obtain ⟨x, rfl⟩ := surj v; exact ⟨x, rfl⟩
  have e : T'.edgeSet ⊆ Sym2.map φ '' (T.edgeSet \ R) := by
    intro z hz
    induction z with
    | _ x' y' =>
      obtain ⟨x, y, h, hr, rfl, rfl⟩ := h2 x' y' hz
      exact ⟨s(x, y), ⟨h, hr⟩, rfl⟩
  have e1 := (Set.ncard_le_ncard e (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have e2 := Set.ncard_sdiff_add_ncard_of_subset hR (Set.toFinite _)
  rw [Set.ncard_coe_finset] at e2
  unfold beta
  omega

end Cactus
