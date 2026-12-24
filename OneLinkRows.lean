module

public import CoreRows
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import FewRows.Bound
import FewRows.Data.Rows5
import FewRows.Data.Rows6
import FewRows.Data.Rows7
import Mathlib.Logic.Equiv.Fintype
import OneFreeRow

/-!
# Rows with one link

Rows with a link to at most one of the rows still there are removed one at a time.

* `bound_of_component`: the bound for a graph with at most seven rows, or with a row whose removal
  leaves a forest of rows.
* `bound_of_one_link`: the bound, if every component of the rows left over is of this kind.
-/

@[expose] public section

namespace OneLinkRows

variable {R : Type*} {L : R → Type*}

/-- The rows `r` and `s` are linked if there is an edge between them. -/
def rowGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph R where
  Adj r s := r ≠ s ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩
  symm := ⟨fun _ _ ⟨h, a, b, hab⟩ ↦ ⟨h.symm, b, a, hab.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The labels of some of the rows. -/
def embed {T : Type*} (f : T → R) (v : Σ t, L (f t)) : Σ r, L r := ⟨f v.1, v.2⟩

lemma embed_injective {T : Type*} {f : T → R} (hf : f.Injective) :
    (embed (L := L) f).Injective := by
  rintro ⟨t, a⟩ ⟨t', a'⟩ h
  obtain rfl : t = t' := hf (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk t) (eq_of_heq (Sigma.mk.inj h).2)

/-- The bound for the degrees holds for some of the rows. -/
lemma degree_comap [Finite R] [∀ r, Finite (L r)] {T : Type*} {f : T → R} (hf : f.Injective)
    {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (degree : ∀ v, {u | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d) (v : Σ t, L (f t)) :
    {u | v.1 ≠ u.1 ∧ (G.comap (embed f)).Adj v u}.ncard ≤ d := by
  refine le_trans (Set.ncard_le_ncard_of_injOn (embed f) ?_ (embed_injective hf).injOn
    (Set.toFinite _)) (degree (embed f v))
  exact fun u ⟨h1, h2⟩ ↦ ⟨fun h3 ↦ h1 (hf h3), h2⟩

/-- Another set of names for the rows. -/
lemma ncard_comap_le [Finite R] [∀ r, Finite (L r)] {T : Type*} (e : T ≃ R)
    (G : SimpleGraph (Σ r, L r)) :
    {x : ∀ t, L (e t) | ∀ r s, r ≠ s → ¬ (G.comap (embed e)).Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (Equiv.piCongrLeft L e) (fun x hx r s hrs ↦ ?_)
    (Equiv.injective _).injOn (Set.toFinite _)
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨s, rfl⟩ := e.surjective s
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  exact hx r s fun h ↦ hrs (congrArg e h)

variable [Fintype R] {d : ℕ}

/-- One row may be linked to all others, and the others form components with at most three rows, or
a forest. -/
lemma bound_of_free_row (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d) (r₀ : R)
    (h : Fintype.card R ≤ 4 ∨ ((rowGraph G).induce {r₀}ᶜ).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : Nonempty R := ⟨r₀⟩
    simp [Fintype.card_ne_zero]
  have label (r : R) : Nonempty (L r) :=
    (Nat.card_pos_iff.mp ((size r).symm ▸ Nat.mul_pos two_pos hd)).1
  let 𝒮 : Set (Set (Σ r, L r)) := {A | ∃ r ≠ r₀, A = {v : Σ r, L r | v.1 = r}}
  have row (A : 𝒮) : ∃ r : ({r₀}ᶜ : Set R), A.1 = {v : Σ r, L r | v.1 = r.1} :=
    let ⟨r, hr, hA⟩ := A.2
    ⟨⟨r, hr⟩, hA⟩
  choose f hf using row
  have inj : f.Injective := fun A B hAB ↦ Subtype.ext (by rw [hf A, hf B, hAB])
  refine OneFreeRow.one_free_row d size G degree r₀ 𝒮 .refl fun C ↦ h.imp (fun h ↦ ?_) fun h ↦ ?_
  · calc C.supp.ncard ≤ Nat.card 𝒮 := by
          have _ := Finite.of_injective f inj
          rw [← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _)
      _ ≤ Nat.card ({r₀}ᶜ : Set R) := Nat.card_le_card_of_injective f inj
      _ ≤ 3 := by
          rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
          omega
  · refine (h.comap (G := OneFreeRow.rowGraph (OneFreeRow.Linked G) 𝒮) ⟨f, ?_⟩ inj).induce _
    have key {A B : 𝒮} (h : ∃ x ∈ A.1, ∃ y ∈ B.1, OneFreeRow.Linked G x y) :
        (rowGraph G).Adj (f A).1 (f B).1 := by
      obtain ⟨⟨r, a⟩, hx, ⟨s, b⟩, hy, hrs, hG⟩ := h
      rw [hf] at hx hy
      obtain rfl : r = f A := hx
      obtain rfl : s = f B := hy
      exact ⟨hrs, a, b, hG⟩
    intro A B hAB
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hAB).2 with h | h
    exacts [key h, (key h).symm]

/-- At most seven rows. -/
lemma bound_of_few_rows [Nonempty R] (rows : Fintype.card R ≤ 7)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Fintype.card_ne_zero]
  have _ (r : R) : Finite (L r) := Nat.finite_of_card_ne_zero (by have := size r; omega)
  by_cases h4 : Fintype.card R ≤ 4
  · exact bound_of_free_row size G degree (Classical.arbitrary R) (.inl h4)
  -- Number the rows.
  have number {n : ℕ} (hn : Fintype.card R = n) (bound : ∀ e : Fin n ≃ R,
      (∀ v : Σ t, L (e t), {u | u.1 ≠ v.1 ∧ (G.comap (embed e)).Adj v u}.ncard ≤ d) →
        2 * d ^ n ≤ {x : ∀ t, L (e t) | ∀ r s, r ≠ s →
          ¬ (G.comap (embed e)).Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard) :
      2 * d ^ Fintype.card R ≤
        {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
    let e := (Fintype.equivFinOfCardEq hn).symm
    rw [hn]
    refine (bound e fun v ↦ ?_).trans (ncard_comap_le e G)
    simpa only [ne_comm] using degree_comap e.injective degree v
  obtain h | h | h : Fintype.card R = 5 ∨ Fintype.card R = 6 ∨ Fintype.card R = 7 := by omega
  · exact number h fun e ↦
      FewRows.two_mul_pow_le_of_proves FewRows.rows5_proves d (fun t ↦ size (e t)) _
  · exact number h fun e ↦
      FewRows.two_mul_pow_le_of_proves FewRows.rows6_proves d (fun t ↦ size (e t)) _
  · exact number h fun e h1 ↦ FewRows.two_mul_pow_le_of_two_div_le d (fun t ↦ size (e t)) _ h1
      fun w nonneg total conflicts ↦ FewRows.rows7_two_div_le nonneg total _ conflicts

/-- **Rows with one link.** Rows that are linked to at most one row still there are removed one at a
time. If every component of the rows left over has at most seven rows, or a row whose removal leaves
a forest, then the bound holds for the whole graph. -/
theorem bound_of_one_link (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (S : Set R) (nonempty : S.Nonempty)
    (removals : Relation.ReflTransGen (fun A B : Set R ↦ ∃ l ∈ A, B = A \ {l} ∧
      {r ∈ B | ∃ a b, G.Adj ⟨l, a⟩ ⟨r, b⟩}.Subsingleton) Set.univ S)
    (H : SimpleGraph S) (linked : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩)
    (components : ∀ C : H.ConnectedComponent, C.supp.ncard ≤ 7 ∨
      ∃ r₀ ∈ C.supp, (H.induce (C.supp \ {r₀})).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : Nonempty R := nonempty.to_type
    simp [Fintype.card_ne_zero]
  have _ (r : R) : Finite (L r) := Nat.finite_of_card_ne_zero (by have := size r; omega)
  refine CoreRows.bound_of_core d (fun r ↦ (size r).ge) G S nonempty ?_ H linked fun C ↦ ?_
  · refine Relation.ReflTransGen.mono (fun A B ⟨l, hl, hB, h⟩ ↦
      ⟨l, hl, hB, fun x ↦ ?_⟩) _ _ removals
    have hlB : l ∉ B := by
      rw [hB]
      exact fun h1 ↦ h1.2 rfl
    by_cases h1 : ∃ r ∈ B, ∃ a b, G.Adj ⟨l, a⟩ ⟨r, b⟩
    · obtain ⟨r, hr, h1⟩ := h1
      refine le_trans (Set.ncard_le_ncard_of_injOn (fun a : L l ↦ (⟨l, a⟩ : Σ r, L r)) ?_
        (fun a _ b _ hab ↦ eq_of_heq (Sigma.mk.inj hab).2) (Set.toFinite _)) (degree ⟨r, x r⟩)
      rintro a ⟨s, hs, ha⟩
      obtain rfl : s = r := h ⟨hs, a, x s, ha⟩ ⟨hr, h1⟩
      exact ⟨fun h2 : l = s ↦ hlB (h2 ▸ hs), ha.symm⟩
    · rw [show {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩} = ∅ from
        Set.eq_empty_of_forall_notMem fun a ⟨r, hr, ha⟩ ↦ h1 ⟨r, hr, a, x r, ha⟩, Set.ncard_empty]
      exact Nat.zero_le d
  · let f (r : C.supp) : R := r.1.1
    have hf : f.Injective := Subtype.val_injective.comp Subtype.val_injective
    have deg := degree_comap (d := d) hf (G := G) (by simpa only [ne_comm] using degree)
    have _ : Nonempty C.supp := C.nonempty_supp.to_subtype
    have card : C.supp.ncard = Fintype.card C.supp := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [card]
    rcases components C with h | ⟨r₀, hr₀, h⟩
    · exact bound_of_few_rows (card ▸ h) (fun r ↦ size (f r)) (G.comap (embed f)) deg
    · refine bound_of_free_row (fun r ↦ size (f r)) (G.comap (embed f)) deg ⟨r₀, hr₀⟩ (.inr ?_)
      refine h.comap ⟨fun r ↦ ⟨r.1.1, r.1.2, fun h1 ↦ r.2 (Subtype.ext h1)⟩, ?_⟩ fun r s hrs ↦
        Subtype.ext (Subtype.ext (congrArg (fun q : ↥(C.supp \ {r₀}) ↦ q.1) hrs))
      rintro r s ⟨h1, a, b, h2⟩
      exact (linked _ _).mpr ⟨fun h3 ↦ h1 (Subtype.ext h3), a, b, h2⟩

end OneLinkRows
