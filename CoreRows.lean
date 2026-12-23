module

public import CoreRows.Main

@[expose] public section

/-!
# Removing rows one at a time

`R` is the finite set of rows, `L r` the set of labels of the row `r`, and `G` a graph on all
labels. Every row has at least `2 * d` labels. An independent transversal is a choice `x` of one
label from each row with no edge between two chosen labels. Edges inside a row play no role. Two
rows are linked if there is an edge between them.

* `bound_of_core`: rows are removed one at a time, each of them such that every choice of labels
  from the rows still there blocks at most `d` of its labels. The set `S` of rows left over is not
  empty. If every component `C` of the graph on `S` has at least `2 * d ^ |C|` independent
  transversals, then `G` has at least `2 * d ^ n`, where `n` is the number of all rows.
* `blocked_le`: at most `d` labels of a row are blocked if the largest numbers of its labels
  adjacent to one label of another row add up to at most `d`.
-/

namespace CoreRows

/-- **Removing rows.** The bound for the components of the rows left over gives the bound for the
whole graph. -/
theorem bound_of_core {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, 2 * d ≤ Nat.card (L r)) (G : SimpleGraph (Σ r, L r))
    (S : Set R) (nonempty : S.Nonempty)
    (removals : Relation.ReflTransGen (fun A B : Set R ↦ ∃ l ∈ A, B = A \ {l} ∧
      ∀ x : ∀ r, L r, {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d) Set.univ S)
    (H : SimpleGraph S) (linked : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩)
    (components : ∀ C : H.ConnectedComponent, 2 * d ^ C.supp.ncard ≤
      {x : ∀ r : C.supp, L r.1 | ∀ r s, r ≠ s → ¬ G.Adj ⟨r.1, x r⟩ ⟨s.1, x s⟩}.ncard) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : Nonempty R := nonempty.to_type
    simp [Fintype.card_ne_zero]
  have _ (r : R) : Finite (L r) := Nat.finite_of_card_ne_zero (by have := size r; omega)
  have key (A : Set R) (h : Relation.ReflTransGen (Removes G d) A S) :
      2 * d ^ A.ncard ≤ (choices G A).ncard := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact bound_of_components nonempty
        (fun r s hrs a b h ↦ (linked r s).mpr ⟨hrs, a, b, h⟩) components
    | head h _ ih => exact Removes.le h hd size ih
  have all := key Set.univ removals
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at all
  refine all.trans (Set.ncard_le_ncard_of_injOn (fun x r ↦ x ⟨r, trivial⟩) ?_ ?_ (Set.toFinite _))
  · exact fun x hx r s hrs ↦ hx ⟨r, trivial⟩ ⟨s, trivial⟩ fun h ↦ hrs (congrArg Subtype.val h)
  · exact fun x _ y _ h ↦ funext fun r ↦ congrFun h r

/-- **Few blocked labels.** A condition under which a row may be removed. -/
theorem blocked_le {R : Type*} {L : R → Type*} [∀ r, Finite (L r)] (d : ℕ)
    (G : SimpleGraph (Σ r, L r)) (l : R) (B : Finset R)
    (sum : ∑ r ∈ B, ⨆ b : L r, {a : L l | G.Adj ⟨l, a⟩ ⟨r, b⟩}.ncard ≤ d) (x : ∀ r, L r) :
    {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d :=
  (ncard_blocked_le l B x).trans sum

end CoreRows
