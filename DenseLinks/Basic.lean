module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Independent transversals and dense links

The rows form a finite type `R`, row `r` has the labels `L r`, and `G` is a graph on
all labels. Edges inside a row play no role.
-/

@[expose] public section

namespace DenseLinks

variable {R : Type*} {L : R → Type*}

/-- No two labels chosen in different rows are adjacent. -/
def Independent (G : SimpleGraph (Σ r, L r)) (x : ∀ r, L r) : Prop :=
  ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩

/-- The number of independent transversals. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) : ℕ := {x | Independent G x}.ncard

/-- The number of neighbours of `v` in the other rows. -/
noncomputable def crossDegree (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : ℕ :=
  {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard

/-- The number of neighbours of `v` in the row `s`. -/
noncomputable def linkDegree (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (s : R) : ℕ :=
  {u : L s | G.Adj v ⟨s, u⟩}.ncard

/-- Two rows are joined if their link is dense: every label of `r` has at least `a` neighbours in
`s`, every label of `s` has at least `b` neighbours in `r`, and `a + b ≥ d`. -/
def denseLinks (G : SimpleGraph (Σ r, L r)) (d : ℕ) : SimpleGraph R where
  Adj r s := r ≠ s ∧ ∃ a b, d ≤ a + b ∧ (∀ v, a ≤ linkDegree G ⟨r, v⟩ s) ∧
    ∀ u, b ≤ linkDegree G ⟨s, u⟩ r
  symm := ⟨fun _ _ ⟨h, a, b, hab, ha, hb⟩ ↦ ⟨h.symm, b, a, by rwa [add_comm], hb, ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end DenseLinks
