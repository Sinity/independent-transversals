module

public import MergeDense.Main

/-!
# Merging rows along dense links

`R` is the finite set of rows, `L r` the set of labels of the row `r`, and `G` a graph on all
labels. Every row has `2 * d` labels, and every label has at most `d` neighbours in other rows. An
independent transversal is a choice `x` of one label from each row with no edge between two chosen
labels. Edges inside a row play no role.

Some rows are merged, two at a time. A label of a merged row is the union of a label of each of the
two rows, so all labels are written as sets of labels of `G`. The labels have masses. Every row has
mass `2`, and at the start each label has mass `1 / d`. A merge chooses the masses `τ v w` of the
new labels `v ∪ w`, with the masses of `v` and `w` as sums.

* `Stage`: the current rows, the masses, and the costs of the merges so far.
* `nbr`: the mass of the neighbours of a label in a row.
* `MergesWith M Q φ g`: one merge. `τ v w` may exceed `2 ^ g` times the product of the masses of `v`
  and `w`, and pairs in conflict may be used, but only by `φ` in total. The costs satisfy
  `φ + g ≤ E - 1`, where `E` is the mass of the conflicts between the two rows.
* `Fits`: the condition on a component of the rows other than `r₀` at the end. It has at most three
  rows, and no label of `r₀` has neighbours in it of mass more than `1` minus the sum of the `φ`.
  Or it is a tree, and the same holds with the sum of the `φ` and `g`.

`bound_of_merges` says that `G` has at least `2 * d ^ n` independent transversals if all components
fit after some merges that leave out the row `r₀`. There is no condition on this row alone.

The other theorems find merges, with the costs `(φ, g)`, for a complete link and for dense links. A
link is dense if the least masses of neighbours on both sides have sum at least `1`.

* `merge_of_complete`, `merge_of_regular`, `merge_of_le`: the costs are `(0, 0)`.
* `merge_of_cut`: the costs are `(φ, g)` if no two sets of labels violate the condition of maximal
  flow and minimal cut by more than `φ`.
* `merge_of_le_three`: the costs are `(0, E - 1)` for labels of mass `1 / d` with `d ≤ 3`.
* `merge_of_dense`: the costs are `(φ, 0)` for the least `φ` in this condition, and `φ ≤ 1 / 4`.
-/

@[expose] public section

namespace MergeDense

open Finset
open scoped Classical

/-- The current rows with the masses of their labels, and for every row the sums of the costs `φ`
and `g` of the merges that led to it. -/
structure Stage (R X : Type*) where
  rows : Finset R
  mass : R → Set X → ℝ
  loss : R → ℝ
  gain : R → ℝ

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The rows of the graph. -/
noncomputable def start (d : ℕ) : Stage R (Σ r, L r) where
  rows := univ
  mass r v := if ∃ a : L r, v = {⟨r, a⟩} then 1 / d else 0
  loss := 0
  gain := 0

/-- Two merged labels are in conflict if there is an edge of `G` between them that joins two
different rows of `G`. -/
def Conflict (G : SimpleGraph (Σ r, L r)) (v w : Set (Σ r, L r)) : Prop :=
  ∃ a ∈ v, ∃ b ∈ w, a.1 ≠ b.1 ∧ G.Adj a b

/-- The mass of the neighbours of `v` in the row `s`. -/
noncomputable def nbr (G : SimpleGraph (Σ r, L r)) (S : Stage R (Σ r, L r))
    (v : Set (Σ r, L r)) (s : R) : ℝ :=
  ∑ w, if Conflict G v w then S.mass s w else 0

/-- The row `Q` is merged into `M`, with costs `φ` and `g`. -/
def MergesWith (G : SimpleGraph (Σ r, L r)) (M Q : R) (φ g : ℝ)
    (S S' : Stage R (Σ r, L r)) : Prop :=
  0 ≤ φ ∧ 0 ≤ g ∧ φ + g ≤ (∑ v, S.mass M v * nbr G S v Q) - 1 ∧
  ∃ τ : Set (Σ r, L r) → Set (Σ r, L r) → ℝ, (∀ v w, 0 ≤ τ v w) ∧
    (∀ v, ∑ w, τ v w = S.mass M v) ∧ (∀ w, ∑ v, τ v w = S.mass Q w) ∧
    (∀ v w, τ v w ≠ 0 → ∑ s ∈ (S.rows.erase Q).erase M, nbr G S (v ∪ w) s ≤ 1) ∧
    ∑ v, ∑ w, max 0 (τ v w -
      if Conflict G v w then 0 else 2 ^ g * (S.mass M v * S.mass Q w)) ≤ φ ∧
    S'.rows = S.rows.erase Q ∧
    S'.mass = Function.update S.mass M (fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) ∧
    S'.loss = Function.update S.loss M (S.loss M + S.loss Q + φ) ∧
    S'.gain = Function.update S.gain M (S.gain M + S.gain Q + g)

/-- One merge of two current rows other than `r₀`. -/
def Merges (G : SimpleGraph (Σ r, L r)) (r₀ : R) (S S' : Stage R (Σ r, L r)) : Prop :=
  ∃ M ∈ S.rows, ∃ Q ∈ S.rows, M ≠ Q ∧ M ≠ r₀ ∧ Q ≠ r₀ ∧ ∃ φ g, MergesWith G M Q φ g S S'

/-- The graph of the current rows other than `r₀`. Two rows are joined if labels of positive mass
are in conflict. -/
def rowGraph (G : SimpleGraph (Σ r, L r)) (r₀ : R) (S : Stage R (Σ r, L r)) :
    SimpleGraph R :=
  SimpleGraph.fromRel fun r s ↦ r ∈ S.rows.erase r₀ ∧ s ∈ S.rows.erase r₀ ∧
    ∃ v w, S.mass r v ≠ 0 ∧ S.mass s w ≠ 0 ∧ Conflict G v w

/-- The condition on a component. -/
def Fits (G : SimpleGraph (Σ r, L r)) (r₀ : R) (S : Stage R (Σ r, L r))
    (C : (rowGraph G r₀ S).ConnectedComponent) : Prop :=
  (C.supp.ncard ≤ 3 ∧ ∀ v, S.mass r₀ v ≠ 0 →
      ∑ r with r ∈ C.supp, (nbr G S v r + S.loss r) ≤ 1) ∨
    (((rowGraph G r₀ S).induce C.supp).IsAcyclic ∧ ∀ v, S.mass r₀ v ≠ 0 →
      ∑ r with r ∈ C.supp, (nbr G S v r + S.loss r + S.gain r) ≤ 1)

/-- The link between two rows is dense. -/
def DenseLink (G : SimpleGraph (Σ r, L r)) (S : Stage R (Σ r, L r)) (M Q : R) : Prop :=
  ∃ x y : ℝ, 1 ≤ x + y ∧ (∀ v, S.mass M v ≠ 0 → x ≤ nbr G S v Q) ∧
    ∀ w, S.mass Q w ≠ 0 → y ≤ nbr G S w M

variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

private def Stage.lib {X : Type*} (S : Stage R X) : Internal.Stage R X :=
  ⟨S.rows, S.mass, S.loss, S.gain⟩

private theorem lib_merges {r₀ : R} {S : Stage R (Σ r, L r)}
    (h : Relation.ReflTransGen (Merges G r₀) (start d) S) :
    Relation.ReflTransGen (Internal.Merges (Internal.CrossAdj G) r₀) (Internal.start d)
      S.lib := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h

/-- **The bound after merges.** The row `r₀` is arbitrary, and all components of the other rows
fit. -/
theorem bound_of_merges (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u : Σ r, L r | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d)
    (r₀ : R) (S : Stage R (Σ r, L r))
    (merges : Relation.ReflTransGen (Merges G r₀) (start d) S)
    (components : ∀ C : (rowGraph G r₀ S).ConnectedComponent,
      (∀ r ∈ C.supp, r ∈ S.rows.erase r₀) → Fits G r₀ S C) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  Internal.bound_of_merges hd size degree (S := S.lib) (lib_merges merges) components

section merges

variable (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
  (degree : ∀ v : Σ r, L r, {u : Σ r, L r | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d)
  {r₀ : R} {S : Stage R (Σ r, L r)} (merges : Relation.ReflTransGen (Merges G r₀) (start d) S)
  {M Q : R} (hM : M ∈ S.rows) (hQ : Q ∈ S.rows) (hMQ : M ≠ Q)
include hd size degree merges hM hQ hMQ

omit hM hQ hMQ in
private theorem lib_valid : S.lib.Valid (Internal.CrossAdj G) r₀ :=
  Internal.valid_of_merges hd size degree (lib_merges merges)

omit hd size degree merges hM hQ hMQ in
private theorem of_lib {φ g : ℝ}
    (h : ∃ S', Internal.MergesWith (Internal.CrossAdj G) M Q φ g S.lib S') :
    ∃ S', MergesWith G M Q φ g S S' :=
  h.elim fun S' h ↦ ⟨⟨S'.rows, S'.mass, S'.loss, S'.gain⟩, h⟩

/-- Halves of the two rows are completely linked: no costs. -/
theorem merge_of_complete (U W : Finset (Set (Σ r, L r))) (hU : ∑ v ∈ U, S.mass M v = 1)
    (hW : ∑ w ∈ W, S.mass Q w = 1)
    (complete : ∀ v ∈ U, ∀ w ∈ W, S.mass M v ≠ 0 → S.mass Q w ≠ 0 → Conflict G v w) :
    ∃ S', MergesWith G M Q 0 0 S S' :=
  of_lib (Internal.exists_merge_of_complete Internal.crossAdj_symm
    (lib_valid hd size degree merges) hM hQ hMQ hU hW complete)

/-- A dense link in which all labels have the same mass of neighbours: no costs. -/
theorem merge_of_regular (x : ℝ) (hx : 1 / 2 ≤ x) (hM' : ∀ v, S.mass M v ≠ 0 → nbr G S v Q = x)
    (hQ' : ∀ w, S.mass Q w ≠ 0 → nbr G S w M = x) : ∃ S', MergesWith G M Q 0 0 S S' :=
  of_lib (Internal.exists_merge_of_regular Internal.crossAdj_symm
    (lib_valid hd size degree merges) hM hQ hMQ hx hM' hQ')

/-- A dense link with masses of neighbours at most `2 * √2 - 2`: no costs. -/
theorem merge_of_le (dense : DenseLink G S M Q)
    (hM' : ∀ v, S.mass M v ≠ 0 → nbr G S v Q ≤ 2 * √2 - 2)
    (hQ' : ∀ w, S.mass Q w ≠ 0 → nbr G S w M ≤ 2 * √2 - 2) : ∃ S', MergesWith G M Q 0 0 S S' :=
  of_lib (Internal.Dense.exists_merge_of_le Internal.crossAdj_symm
    (lib_valid hd size degree merges) hM hQ hMQ dense hM' hQ')

/-- A dense link and any costs that satisfy the condition of maximal flow and minimal cut. -/
theorem merge_of_cut (dense : DenseLink G S M Q) (φ g : ℝ) (hφ : 0 ≤ φ) (hg : 0 ≤ g)
    (cost : φ + g ≤ (∑ v, S.mass M v * nbr G S v Q) - 1)
    (cut : ∀ U W : Finset (Set (Σ r, L r)), ∑ v ∈ U, S.mass M v + ∑ w ∈ W, S.mass Q w - 2 ≤
      2 ^ g * (∑ v ∈ U, ∑ w ∈ W, if Conflict G v w then 0 else S.mass M v * S.mass Q w) + φ) :
    ∃ S', MergesWith G M Q φ g S S' :=
  of_lib (Internal.Dense.exists_merge
    (lib_valid hd size degree merges) hM hQ hMQ dense hφ hg cost
    (Internal.cut_of_conflict cut))

/-- A dense link between labels of mass `1 / d` with `d ≤ 3`. -/
theorem merge_of_le_three (dense : DenseLink G S M Q) (hd3 : d ≤ 3)
    (hM' : ∀ v, S.mass M v = 0 ∨ S.mass M v = 1 / d)
    (hQ' : ∀ w, S.mass Q w = 0 ∨ S.mass Q w = 1 / d) :
    ∃ S', MergesWith G M Q 0 ((∑ v, S.mass M v * nbr G S v Q) - 1) S S' :=
  of_lib (Internal.Dense.exists_merge_of_le_three Internal.crossAdj_symm
    (lib_valid hd size degree merges) hM hQ hMQ dense hd hd3 hM' hQ')

/-- Any dense link, with the least `φ` that this condition allows. -/
theorem merge_of_dense (dense : DenseLink G S M Q) :
    ∃ φ ≤ (1 / 4 : ℝ), (∀ ψ : ℝ, (∀ U W : Finset (Set (Σ r, L r)),
        ∑ v ∈ U, S.mass M v + ∑ w ∈ W, S.mass Q w - 2 ≤
          ∑ v ∈ U, ∑ w ∈ W, (if Conflict G v w then 0 else S.mass M v * S.mass Q w) + ψ) → φ ≤ ψ) ∧
      ∃ S', MergesWith G M Q φ 0 S S' :=
  (Internal.Dense.exists_merge_of_dense Internal.crossAdj_symm
    (lib_valid hd size degree merges) hM hQ hMQ dense).imp fun _ h ↦
    ⟨h.1, fun ψ hψ ↦ h.2.1 ψ (Internal.cut_of_conflict fun U W ↦
      (hψ U W).trans_eq (by rw [one_mul]; rfl)), of_lib h.2.2⟩

end merges

end MergeDense
