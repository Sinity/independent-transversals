module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Choices on a set of rows

`choices G A` is the set of independent choices of one label from each row in `A`.

* `mul_le_union`: the numbers of choices multiply if two sets of rows have no edge between them;
* `mul_le_insert`: a row of at least `2 * d` labels, of which any choice on the rows `B` blocks at
  most `d`, multiplies the number of choices on `B` by at least `d`.
-/

@[expose] public section

namespace CoreRows

variable {R : Type*} {L : R → Type*}

/-- The independent choices of one label from each row in `A`. -/
def choices (G : SimpleGraph (Σ r, L r)) (A : Set R) : Set (∀ r : A, L r) :=
  {x | ∀ r s : A, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}

variable {G : SimpleGraph (Σ r, L r)} [Finite R] [∀ r, Finite (L r)]

theorem mul_le_union {A B : Set R} (disjoint : Disjoint A B)
    (apart : ∀ r ∈ A, ∀ s ∈ B, ∀ a b, ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩) :
    (choices G A).ncard * (choices G B).ncard ≤ (choices G (A ∪ B)).ncard := by
  classical
  let join (p : (∀ r : A, L r) × (∀ r : B, L r)) (r : ↥(A ∪ B)) : L r :=
    if h : r.1 ∈ A then p.1 ⟨r, h⟩ else p.2 ⟨r, r.2.resolve_left h⟩
  have left (p) (r : A) : join p ⟨r, Or.inl r.2⟩ = p.1 r := dite_eq_left r.2
  have right (p) (r : B) : join p ⟨r, Or.inr r.2⟩ = p.2 r :=
    dite_eq_right fun h ↦ Set.disjoint_left.mp disjoint h r.2
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn join ?_ ?_ (Set.toFinite _)
  · rintro p ⟨hp, hq⟩ ⟨r, hr⟩ ⟨s, hs⟩ hrs
    have hrs' : r ≠ s := fun h ↦ hrs (Subtype.ext h)
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · rw [left p ⟨r, hr⟩, left p ⟨s, hs⟩]
      exact hp ⟨r, hr⟩ ⟨s, hs⟩ fun h ↦ hrs' (congrArg Subtype.val h)
    · exact apart r hr s hs _ _
    · exact fun h ↦ apart s hs r hr _ _ h.symm
    · rw [right p ⟨r, hr⟩, right p ⟨s, hs⟩]
      exact hq ⟨r, hr⟩ ⟨s, hs⟩ fun h ↦ hrs' (congrArg Subtype.val h)
  · intro p _ q _ h
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · rw [← left p r, h, left q r]
    · rw [← right p r, h, right q r]

theorem mul_le_insert {B : Set R} {l : R} (hl : l ∉ B) {d : ℕ} (size : 2 * d ≤ Nat.card (L l))
    (blocked : ∀ x : ∀ r : B, L r, {a : L l | ∃ r : B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d) :
    d * (choices G B).ncard ≤ (choices G (insert l B)).ncard := by
  classical
  have free (x : ∀ r : B, L r) :
      ∃ f : Fin d → L l, f.Injective ∧ ∀ i, ∀ r : B, ¬ G.Adj ⟨l, f i⟩ ⟨r, x r⟩ := by
    let S : Set (L l) := {a | ∃ r : B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}
    have h : d ≤ Nat.card ↥Sᶜ := by
      have h₁ := Set.ncard_add_ncard_compl S
      have h₂ : S.ncard ≤ d := blocked x
      rw [Nat.card_coe_set_eq]
      omega
    have _ := Fintype.ofFinite ↥Sᶜ
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := ↥Sᶜ)
      (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
    exact ⟨fun i ↦ f i, Subtype.val_injective.comp f.injective, fun i r h ↦ (f i).2 ⟨r, h⟩⟩
  choose f injective free using free
  let extend (p : Fin d × (∀ r : B, L r)) (r : ↥(insert l B)) : L r :=
    if h : r.1 = l then cast (congrArg L h.symm) (f p.2 p.1) else p.2 ⟨r, r.2.resolve_left h⟩
  have new (p) : extend p ⟨l, Or.inl rfl⟩ = f p.2 p.1 := dite_eq_left rfl
  have old (p) (r : B) : extend p ⟨r, Or.inr r.2⟩ = p.2 r :=
    dite_eq_right fun h : r.1 = l ↦ hl (h ▸ r.2)
  have card : d * (choices G B).ncard = ((Set.univ : Set (Fin d)) ×ˢ choices G B).ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  rw [card]
  refine Set.ncard_le_ncard_of_injOn extend ?_ ?_ (Set.toFinite _)
  · rintro p ⟨-, hp⟩ ⟨r, hr⟩ ⟨s, hs⟩ hrs
    have hrs' : r ≠ s := fun h ↦ hrs (Subtype.ext h)
    rcases hr with rfl | hr <;> rcases hs with rfl | hs
    · exact absurd rfl hrs'
    · rw [new, old p ⟨s, hs⟩]
      exact free p.2 p.1 ⟨s, hs⟩
    · rw [new, old p ⟨r, hr⟩]
      exact fun h ↦ free p.2 p.1 ⟨r, hr⟩ h.symm
    · rw [old p ⟨r, hr⟩, old p ⟨s, hs⟩]
      exact hp ⟨r, hr⟩ ⟨s, hs⟩ fun h ↦ hrs' (congrArg Subtype.val h)
  · intro p _ q _ h
    have h₂ : p.2 = q.2 := funext fun r ↦ by rw [← old p r, h, old q r]
    have h₁ : f p.2 p.1 = f q.2 q.1 := by rw [← new p, h, new q]
    rw [h₂] at h₁
    exact Prod.ext (injective _ h₁) h₂

end CoreRows
