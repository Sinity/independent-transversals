module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-! The statements of `CheckOneLinkRows.lean` without proofs, for Comparator. -/

@[expose] public section

namespace OneLinkRowsCheck

/-- **The remark after Theorem 8.8.** Every row has `2 * d` labels, and every label has at most `d`
neighbours in other rows. Rows are removed one at a time; a row may be removed if it is linked to at
most one of the rows still there. The set `S` of rows left over is not empty, and `H` is the graph of
the links between them. If every component of `H` has at most seven rows, or a row whose removal
leaves a forest, then `G` has at least `2 * d ^ n` independent transversals. -/
theorem bound_of_one_link {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (S : Set R) (nonempty : S.Nonempty)
    (removals : Relation.ReflTransGen (fun A B : Set R ↦ ∃ l ∈ A, B = A \ {l} ∧
      {r ∈ B | ∃ a b, G.Adj ⟨l, a⟩ ⟨r, b⟩}.Subsingleton) Set.univ S)
    (H : SimpleGraph S) (linked : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩)
    (components : ∀ C : H.ConnectedComponent, C.supp.ncard ≤ 7 ∨
      ∃ r₀ ∈ C.supp, (H.induce (C.supp \ {r₀})).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end OneLinkRowsCheck
