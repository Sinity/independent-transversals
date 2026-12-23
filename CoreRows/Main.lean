module

public import CoreRows.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing rows one at a time

* `ncard_blocked_le`: a bound for the number of labels of a row blocked by the other rows;
* `Removes.le`: removing a row in which at most `d` labels are blocked keeps the bound;
* `bound_of_components`: the bound for a set of rows follows from the bound for its components.
-/

@[expose] public section

namespace CoreRows

variable {R : Type*} {L : R → Type*}

/-- `B` arises from `A` by removing a row `l` in which every choice of labels from the rows of `B`
blocks at most `d` labels. -/
def Removes (G : SimpleGraph (Σ r, L r)) (d : ℕ) (A B : Set R) : Prop :=
  ∃ l ∈ A, B = A \ {l} ∧
    ∀ x : ∀ r, L r, {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d

variable {G : SimpleGraph (Σ r, L r)} {d : ℕ} [Finite R] [∀ r, Finite (L r)]

omit [Finite R] in
/-- The number of blocked labels of the row `l` is at most the sum of the largest numbers of its
labels adjacent to one label of another row. -/
theorem ncard_blocked_le (l : R) (B : Finset R) (x : ∀ r, L r) :
    {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤
      ∑ r ∈ B, ⨆ b : L r, {a : L l | G.Adj ⟨l, a⟩ ⟨r, b⟩}.ncard := by
  have h : {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩} =
      ⋃ r ∈ B, {a : L l | G.Adj ⟨l, a⟩ ⟨r, x r⟩} := by
    ext a
    simp
  rw [h]
  refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  exact le_ciSup (f := fun b : L r ↦ {a : L l | G.Adj ⟨l, a⟩ ⟨r, b⟩}.ncard)
    (Set.finite_range _).bddAbove (x r)

/-- Removing a row keeps the bound. -/
theorem Removes.le {A B : Set R} (h : Removes G d A B) (hd : 0 < d)
    (size : ∀ r, 2 * d ≤ Nat.card (L r)) (bound : 2 * d ^ B.ncard ≤ (choices G B).ncard) :
    2 * d ^ A.ncard ≤ (choices G A).ncard := by
  classical
  obtain ⟨l, hl, rfl, blocked⟩ := h
  have nonempty (r : R) : Nonempty (L r) :=
    (Nat.card_pos_iff.mp ((Nat.mul_pos two_pos hd).trans_le (size r))).1
  have step := mul_le_insert (G := G) (B := A \ {l}) (fun h ↦ h.2 rfl) (size l) fun x ↦ by
    let x' (r : R) : L r := if h : r ∈ A \ {l} then x ⟨r, h⟩ else (nonempty r).some
    refine le_trans (le_of_eq (congrArg Set.ncard ?_)) (blocked x')
    ext a
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, r.2, ?_⟩, fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr⟩, ?_⟩⟩
    · rwa [show x' r = x r from dite_eq_left r.2]
    · rwa [show x' r = x ⟨r, hr⟩ from dite_eq_left hr] at h
  rw [Set.insert_sdiff_self_of_mem hl] at step
  rw [← Set.ncard_sdiff_singleton_add_one hl, pow_succ]
  calc 2 * (d ^ (A \ {l}).ncard * d) = d * (2 * d ^ (A \ {l}).ncard) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left d bound).trans step

/-- The bound for a set `S` of rows from the bound for the components of a graph `H` on `S` that
joins any two rows with an edge between them. -/
theorem bound_of_components {S : Set R} (nonempty : S.Nonempty) {H : SimpleGraph S}
    (linked : ∀ r s : S, r ≠ s → ∀ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩ → H.Adj r s)
    (components : ∀ C : H.ConnectedComponent, 2 * d ^ C.supp.ncard ≤
      {x : ∀ r : C.supp, L r.1 | ∀ r s, r ≠ s → ¬ G.Adj ⟨r.1, x r⟩ ⟨s.1, x s⟩}.ncard) :
    2 * d ^ S.ncard ≤ (choices G S).ncard := by
  classical
  let rows (C : H.ConnectedComponent) : Set R := Subtype.val '' C.supp
  have one (C : H.ConnectedComponent) : 2 * d ^ (rows C).ncard ≤ (choices G (rows C)).ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (components C).trans ?_
    have lift (r : rows C) : ∃ h : r.1 ∈ S, ⟨r, h⟩ ∈ C.supp := by
      obtain ⟨_, s, hs, rfl⟩ := r
      exact ⟨s.2, hs⟩
    refine Set.ncard_le_ncard_of_injOn (fun x r ↦ x ⟨⟨r, (lift r).1⟩, (lift r).2⟩) ?_ ?_
      (Set.toFinite _)
    · exact fun x hx r s hrs ↦ hx ⟨_, (lift r).2⟩ ⟨_, (lift s).2⟩ fun h ↦
        hrs (Subtype.ext (congrArg (fun t : C.supp ↦ (t : R)) h))
    · exact fun x _ y _ h ↦ funext fun r ↦ congrFun h ⟨r, r, r.2, rfl⟩
  have apart {C C' : H.ConnectedComponent} (hC : C ≠ C') : ∀ r ∈ rows C, ∀ s ∈ rows C',
      r ≠ s ∧ ∀ a b, ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩ := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    have ne : r ≠ s := by
      rintro rfl
      exact hC (hr.symm.trans hs)
    refine ⟨fun h ↦ ne (Subtype.ext h), fun a b h ↦ hC ?_⟩
    have adj : H.Adj r s := linked r s ne a b h
    exact hr.symm.trans ((SimpleGraph.ConnectedComponent.sound adj.reachable).trans hs)
  have many (t : Finset H.ConnectedComponent) (ht : t.Nonempty) :
      2 * d ^ (⋃ C ∈ t, rows C).ncard ≤ (choices G (⋃ C ∈ t, rows C)).ncard := by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton C =>
      rw [show ⋃ C' ∈ ({C} : Finset H.ConnectedComponent), rows C' = rows C by simp]
      exact one C
    | cons C t hC _ ih =>
      have away : ∀ r ∈ rows C, ∀ s ∈ ⋃ C' ∈ t, rows C',
          r ≠ s ∧ ∀ a b, ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩ := by
        intro r hr s hs
        simp only [Set.mem_iUnion] at hs
        obtain ⟨C', hC', hs⟩ := hs
        exact apart (fun h : C = C' ↦ hC (h ▸ hC')) r hr s hs
      have disjoint : Disjoint (rows C) (⋃ C' ∈ t, rows C') :=
        Set.disjoint_left.mpr fun r hr hs ↦ (away r hr r hs).1 rfl
      rw [show ⋃ C' ∈ Finset.cons C t hC, rows C' = rows C ∪ ⋃ C' ∈ t, rows C' by simp,
        Set.ncard_union_eq disjoint]
      refine le_trans ?_ (mul_le_union disjoint fun r hr s hs ↦ (away r hr s hs).2)
      refine le_trans ?_ (Nat.mul_le_mul (one C) ih)
      rw [pow_add]
      nlinarith [Nat.zero_le (d ^ (rows C).ncard * d ^ (⋃ C' ∈ t, rows C').ncard)]
  have _ := Fintype.ofFinite H.ConnectedComponent
  obtain ⟨r, hr⟩ := nonempty
  have all := many Finset.univ ⟨H.connectedComponentMk ⟨r, hr⟩, Finset.mem_univ _⟩
  have union : ⋃ C ∈ (Finset.univ : Finset H.ConnectedComponent), rows C = S := by
    ext s
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨_, s', _, h⟩ ↦ h ▸ s'.2, fun h ↦ ⟨H.connectedComponentMk ⟨s, h⟩, ⟨s, h⟩, rfl, rfl⟩⟩
  rwa [union] at all

end CoreRows
