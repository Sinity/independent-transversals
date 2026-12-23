module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Conflicts between labels in different rows

Row `i` has the labels `L i`, and `G` is a graph on all labels. Edges inside a row play no role, so
the conflicts are the edges between labels in different rows.
-/

@[expose] public section

namespace SimpleGraph
open Finset

variable {ι : Type*} {L : ι → Type*}

/-- The conflicts: edges between labels in different rows. -/
def conflicts (G : SimpleGraph (Σ i, L i)) : SimpleGraph (Σ i, L i) where
  Adj u v := v.1 ≠ u.1 ∧ G.Adj u v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

variable [Fintype (Σ i, L i)] (G : SimpleGraph (Σ i, L i))

/-- The labels in conflict with `x`. -/
theorem filter_conflicts (x : Σ i, L i) [d : DecidablePred fun v => G.conflicts.Adj x v]
    [d' : DecidablePred fun v : Σ i, L i => v.1 ≠ x.1 ∧ G.Adj x v] :
    univ.filter (fun v => G.conflicts.Adj x v) = univ.filter fun v => v.1 ≠ x.1 ∧ G.Adj x v :=
  @filter_congr _ _ _ d d' univ fun _ _ => Iff.rfl

/-- The labels in conflict with `x` or with `y`. -/
theorem filter_conflicts_or (x y : Σ i, L i)
    [d : DecidablePred fun v => G.conflicts.Adj x v ∨ G.conflicts.Adj y v]
    [d' : DecidablePred fun v : Σ i, L i => (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v)] :
    univ.filter (fun v => G.conflicts.Adj x v ∨ G.conflicts.Adj y v) =
      univ.filter fun v => (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v) :=
  @filter_congr _ _ _ d d' univ fun _ _ => Iff.rfl

end SimpleGraph
