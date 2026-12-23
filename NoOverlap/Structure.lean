module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
# Labels with neighbours in two rows

Only edges between different rows count (`Cross`). Suppose that two neighbours of a label are
adjacent if they lie in different rows. Call a label *wide* if it has neighbours in two different
rows. The wide labels fall into classes, given by a colour, such that two wide labels in different
rows are adjacent exactly if they have the same colour (`cross_iff`).
-/

namespace NoOverlap

variable {R : Type*} {L : R → Type*}

/-- Adjacent labels in different rows. -/
def Cross (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : Prop := u.1 ≠ v.1 ∧ G.Adj u v

/-- Neighbours of a label in different rows are adjacent. -/
def Closed (G : SimpleGraph (Σ r, L r)) : Prop :=
  ∀ u v w, Cross G v u → Cross G v w → u.1 ≠ w.1 → Cross G u w

/-- The label has neighbours in two different rows. -/
def Wide (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : Prop :=
  ∃ u w, Cross G v u ∧ Cross G v w ∧ u.1 ≠ w.1

/-- Equal, adjacent, or in the same row with a common neighbour. -/
def Near (G : SimpleGraph (Σ r, L r)) (u w : Σ r, L r) : Prop :=
  u = w ∨ Cross G u w ∨ (u.1 = w.1 ∧ ∃ z, Cross G z u ∧ Cross G z w)

/-- The colour of a label. -/
def color (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : Set (Σ r, L r) := {w | Near G v w}

variable {G : SimpleGraph (Σ r, L r)} {u v w z : Σ r, L r}

theorem Cross.symm (h : Cross G u v) : Cross G v u := ⟨h.1.symm, h.2.symm⟩

theorem Near.symm (h : Near G u w) : Near G w u := by
  rcases h with rfl | h | ⟨h, z, h1, h2⟩
  exacts [Or.inl rfl, Or.inr (Or.inl h.symm), Or.inr (Or.inr ⟨h.symm, z, h2, h1⟩)]

theorem Wide.cross (hG : Closed G) (hv : Wide G v) (h : Cross G v w) : Wide G w := by
  obtain ⟨u, u', h1, h2, h3⟩ := hv
  by_cases h4 : u.1 = w.1
  · exact ⟨v, u', h.symm, hG _ _ _ h h2 (h4 ▸ h3), h2.1⟩
  · exact ⟨v, u, h.symm, hG _ _ _ h h1 (Ne.symm h4), h1.1⟩

/-- Every neighbour of `v` is adjacent to every label that shares a neighbour with `v`. -/
theorem cross_of_common (hG : Closed G) (hv : Wide G v) (h : Cross G u v) (hvw : v.1 = w.1)
    (h1 : Cross G z v) (h2 : Cross G z w) : Cross G u w := by
  have huw : u.1 ≠ w.1 := hvw ▸ h.1
  by_cases h3 : u.1 = z.1
  · obtain ⟨y, hy, hyz⟩ : ∃ y, Cross G v y ∧ y.1 ≠ z.1 := by
      obtain ⟨y, y', k1, k2, k3⟩ := hv
      by_cases h4 : y.1 = z.1
      · exact ⟨y', k2, fun h5 => k3 (h4.trans h5.symm)⟩
      · exact ⟨y, k1, h4⟩
    have h4 : Cross G y w :=
      hG _ _ _ (hG _ _ _ h1.symm hy hyz.symm) h2 (hvw ▸ hy.1.symm)
    exact hG _ _ _ (hG _ _ _ hy h.symm (h3 ▸ hyz)) h4 huw
  · exact hG _ _ _ (hG _ _ _ h1.symm h.symm (Ne.symm h3)) h2 huw

theorem Near.trans (hG : Closed G) (hv : Wide G v) (h : Near G u v) (h' : Near G v w) :
    Near G u w := by
  rcases h with rfl | h | ⟨h, z, h1, h2⟩
  · exact h'
  · rcases h' with rfl | h' | ⟨h', z, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · by_cases e : u.1 = w.1
      · exact Or.inr (Or.inr ⟨e, v, h.symm, h'⟩)
      · exact Or.inr (Or.inl (hG _ _ _ h.symm h' e))
    · exact Or.inr (Or.inl (cross_of_common hG hv h h' h1 h2))
  · rcases h' with rfl | h' | ⟨h', z', h1', h2'⟩
    · exact Or.inr (Or.inr ⟨h, z, h1, h2⟩)
    · exact Or.inr (Or.inl (cross_of_common hG hv h'.symm h.symm h2 h1).symm)
    · exact Or.inr (Or.inr ⟨h.trans h', z, h1, cross_of_common hG hv h2 h' h1' h2'⟩)

/-- **The colours.** -/
theorem cross_iff (hG : Closed G) (hv : Wide G v) (hrow : v.1 ≠ w.1) :
    Cross G v w ↔ Wide G w ∧ color G w = color G v := by
  constructor
  · intro h
    have hw := hv.cross hG h
    refine ⟨hw, Set.ext fun z => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · exact Near.trans hG hw (Or.inr (Or.inl h)) h1
    · exact Near.trans hG hv (Or.inr (Or.inl h.symm)) h1
  · rintro ⟨_, h⟩
    have : w ∈ color G v := h ▸ (Or.inl rfl : Near G w w)
    rcases this with rfl | h | ⟨h, _⟩
    exacts [absurd rfl hrow, h, absurd h hrow]

/-- All neighbours of a label that is not wide lie in one row. -/
theorem row_eq (hv : ¬Wide G v) (h1 : Cross G v u) (h2 : Cross G v w) : u.1 = w.1 := by
  by_contra h
  exact hv ⟨u, w, h1, h2, h⟩

end NoOverlap
