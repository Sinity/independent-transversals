module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-!
# The search for a transversal

The labels `V` lie in rows, and `G` is the graph of conflicts. A partial transversal is a set of
labels without conflicts that has at most one label in every row.

Let `W` be a set of marked labels, and `R` a set of rows, each with a marked label. If there is no
transversal of `R` with marked labels, then there are a partial transversal `Y ≠ ∅` and for every
`y ∈ Y` a marked label `a y` in conflict with `y`, such that every marked label in the rows of `Y`
is in conflict with some `y` or some `a y`. This is a form of Haxell's argument. In place of a
sequence of moves we consider a set `Y` of largest size that belongs to a family of transversals
closed under the moves that remain possible.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  {G : SimpleGraph V} {row : V → ι}

/-- A set of labels without conflicts and with at most one label in every row. -/
structure IsPartial (G : SimpleGraph V) (row : V → ι) (M : Finset V) : Prop where
  inj : ∀ x ∈ M, ∀ y ∈ M, row x = row y → x = y
  indep : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem IsPartial.subset {M M' : Finset V} (h : IsPartial G row M) (hM : M' ⊆ M) :
    IsPartial G row M' :=
  ⟨fun x hx y hy => h.inj x (hM hx) y (hM hy), fun x hx y hy => h.indep x (hM hx) y (hM hy)⟩

/-- Put the label `v` into `X`, in place of the label in its row. -/
def put (row : V → ι) (X : Finset V) (v : V) : Finset V := insert v {x ∈ X | row x ≠ row v}

omit [Fintype V] in
theorem mem_put {X : Finset V} {v x : V} : x ∈ put row X v ↔ x = v ∨ x ∈ X ∧ row x ≠ row v := by
  simp [put]

omit [Fintype V] in
theorem IsPartial.put {X : Finset V} (h : IsPartial G row X) {v : V}
    (hv : ∀ x ∈ X, ¬G.Adj v x) : IsPartial G row (put row X v) := by
  constructor
  · intro x hx₀ y hy₀ hxy
    obtain rfl | ⟨hx, hx'⟩ := mem_put.1 hx₀ <;> obtain rfl | ⟨hy, hy'⟩ := mem_put.1 hy₀
    · rfl
    · exact absurd hxy.symm hy'
    · exact absurd hxy hx'
    · exact h.inj x hx y hy hxy
  · intro x hx₀ y hy₀ hxy
    obtain rfl | ⟨hx, -⟩ := mem_put.1 hx₀ <;> obtain rfl | ⟨hy, -⟩ := mem_put.1 hy₀
    · exact G.loopless.irrefl _ hxy
    · exact hv y hy hxy
    · exact hv x hx hxy.symm
    · exact h.indep x hx y hy hxy

omit [Fintype V] in
theorem image_put (X : Finset V) (v : V) :
    (put row X v).image row = insert (row v) (X.image row) := by
  ext i
  simp only [mem_image, mem_put, mem_insert]
  constructor
  · rintro ⟨x, rfl | ⟨hx, -⟩, rfl⟩
    exacts [.inl rfl, .inr ⟨x, hx, rfl⟩]
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨v, .inl rfl, rfl⟩
    · by_cases h : row x = row v
      · exact ⟨v, .inl rfl, h.symm⟩
      · exact ⟨x, .inr ⟨hx, h⟩, rfl⟩

/-- A stage of the search. `H` is a family of transversals of the rows `Q` with marked labels. They
all contain `Y`, and every label `y ∈ Y` is in conflict with the marked label `a y`. A marked label
in the rows `R` that is in conflict with none of these labels can be put into a member of `H`
whenever it is in conflict with none of its labels; it lies outside the row `ρ` and the rows of
`Y`. -/
structure Stage (G : SimpleGraph V) (row : V → ι) (W : Finset V) (R Q : Finset ι) (ρ : ι)
    (H : Finset (Finset V)) (Y : Finset V) (a : V → V) : Prop where
  nonempty : H.Nonempty
  isPartial : ∀ X ∈ H, IsPartial G row X
  marked : ∀ X ∈ H, X ⊆ W
  rows : ∀ X ∈ H, X.image row = Q
  subset : ∀ X ∈ H, Y ⊆ X
  center : ∀ y ∈ Y, a y ∈ W ∧ row (a y) ∈ R ∧ G.Adj y (a y)
  move : ∀ X ∈ H, ∀ v ∈ W, row v ∈ R → (∀ y ∈ Y, ¬G.Adj v y ∧ ¬G.Adj v (a y)) →
    (∀ x ∈ X, ¬G.Adj v x) → row v ≠ ρ ∧ row v ∉ Y.image row ∧ put row X v ∈ H

omit [Fintype V] in
open scoped Classical in
/-- If a marked label `b` in `ρ` or in a row of `Y` is in conflict with no label of `Y` and no
`a y`, then the set `Y` can be enlarged by the labels in conflict with `b`. -/
theorem Stage.extend {W : Finset V} {R Q : Finset ι} {ρ : ι} {H : Finset (Finset V)} {Y : Finset V}
    {a : V → V} (st : Stage G row W R Q ρ H Y a) (hQ : Q ⊆ R) (hρ : ρ ∈ R) {b : V} (hb : b ∈ W)
    (hrow : row b = ρ ∨ row b ∈ Y.image row) (free : ∀ y ∈ Y, ¬G.Adj b y ∧ ¬G.Adj b (a y)) :
    ∃ H' Y' a', Y.card < Y'.card ∧ Stage G row W R Q ρ H' Y' a' := by
  obtain ⟨Z, hZ, least⟩ := exists_min_image H (fun X => #{x ∈ X | G.Adj b x}) st.nonempty
  set B : Finset V := {x ∈ Z | G.Adj b x} with hB
  have hbR : row b ∈ R := by
    obtain h | h := hrow
    · exact h ▸ hρ
    · exact hQ (st.rows Z hZ ▸ image_subset_image (st.subset Z hZ) h)
  have B_nonempty : B.Nonempty := by
    by_contra h
    have hfree : ∀ x ∈ Z, ¬G.Adj b x := fun x hx hbx => h ⟨x, mem_filter.2 ⟨hx, hbx⟩⟩
    have := st.move Z hZ b hb hbR free hfree
    exact hrow.elim this.1 this.2.1
  have B_notMem : ∀ x ∈ B, x ∉ Y := fun x hx hxY => (free x hxY).1 (mem_filter.1 hx).2
  have B_disj : Disjoint Y B := disjoint_left.2 fun x hx hxB => B_notMem x hxB hx
  refine ⟨{X ∈ H | {x ∈ X | G.Adj b x} = B}, Y ∪ B, fun y => if y ∈ Y then a y else b, ?_, ?_⟩
  · rw [card_union_of_disjoint B_disj]
    exact Nat.lt_add_of_pos_right (card_pos.2 B_nonempty)
  have mem : ∀ X ∈ ({X ∈ H | {x ∈ X | G.Adj b x} = B} : Finset (Finset V)),
      X ∈ H ∧ {x ∈ X | G.Adj b x} = B := fun X hX => mem_filter.1 hX
  refine ⟨⟨Z, mem_filter.2 ⟨hZ, rfl⟩⟩, fun X hX => st.isPartial X (mem X hX).1,
    fun X hX => st.marked X (mem X hX).1, fun X hX => st.rows X (mem X hX).1, fun X hX => ?_,
    fun y hy => ?_, fun X hX v hv hvR hfree hvX => ?_⟩
  · refine union_subset (st.subset X (mem X hX).1) ?_
    rw [← (mem X hX).2]
    exact filter_subset _ _
  · by_cases h : y ∈ Y
    · simpa [h] using st.center y h
    · have hyB : y ∈ B := (mem_union.1 hy).resolve_left h
      simpa [h] using ⟨hb, hbR, (mem_filter.1 hyB).2.symm⟩
  · obtain ⟨hXH, hXB⟩ := mem X hX
    have hvb : ¬G.Adj v b := by
      obtain ⟨y, hy⟩ := B_nonempty
      simpa [B_notMem y hy] using (hfree y (mem_union_right _ hy)).2
    obtain ⟨h1, h2, h3⟩ := st.move X hXH v hv hvR (fun y hy => by
      simpa [hy] using hfree y (mem_union_left _ hy)) hvX
    have sub : {x ∈ put row X v | G.Adj b x} ⊆ B := by
      intro x hx
      obtain ⟨hx, hbx⟩ := mem_filter.1 hx
      obtain rfl | ⟨hx, -⟩ := mem_put.1 hx
      · exact absurd hbx.symm hvb
      · exact hXB ▸ mem_filter.2 ⟨hx, hbx⟩
    have eq : {x ∈ put row X v | G.Adj b x} = B := eq_of_subset_of_card_le sub (least _ h3)
    refine ⟨h1, fun h => ?_, mem_filter.2 ⟨h3, eq⟩⟩
    rw [image_union, mem_union] at h
    obtain ⟨y, hy, hyv⟩ := mem_image.1 (h.resolve_left h2)
    obtain ⟨hy, hby⟩ := mem_filter.1 (eq ▸ hy)
    obtain rfl | ⟨-, hne⟩ := mem_put.1 hy
    · exact hvb hby.symm
    · exact hne hyv

/-- **The search.** Let every row in `R` have a marked label, and let `R` have no transversal with
marked labels. Let `Q₀ ⊆ R` be rows that have one. Then there are such a transversal `X` of a set
`Q ⊇ Q₀` of rows, a set `Y ⊆ X`, not empty, and marked labels `a y` in conflict with `y` for
`y ∈ Y`, such that every marked label in the rows of `Y` is in conflict with some `y` or `a y`. -/
theorem exists_dominating {W : Finset V} {R Q₀ : Finset ι} (hR : ∀ i ∈ R, ∃ v ∈ W, row v = i)
    (none : ∀ X ⊆ W, IsPartial G row X → X.image row ≠ R) (hQ₀ : Q₀ ⊆ R)
    (some : ∃ X ⊆ W, IsPartial G row X ∧ X.image row = Q₀) :
    ∃ X Y : Finset V, ∃ a : V → V, X ⊆ W ∧ IsPartial G row X ∧ Q₀ ⊆ X.image row ∧
      X.image row ⊆ R ∧ Y ⊆ X ∧ Y.Nonempty ∧
      (∀ y ∈ Y, a y ∈ W ∧ row (a y) ∈ R ∧ G.Adj y (a y)) ∧
      ∀ v ∈ W, row v ∈ Y.image row → ∃ y ∈ Y, G.Adj v y ∨ G.Adj v (a y) := by
  classical
  -- a largest set `Q` of rows
  obtain ⟨Q, hQ, largest⟩ := exists_max_image
    ({Q ∈ R.powerset | Q₀ ⊆ Q ∧ ∃ X ⊆ W, IsPartial G row X ∧ X.image row = Q}) card
    ⟨Q₀, mem_filter.2 ⟨mem_powerset.2 hQ₀, Subset.rfl, some⟩⟩
  obtain ⟨hQR, hQQ, X₀, hXW, hX₀, hXQ⟩ := mem_filter.1 hQ
  have hQR : Q ⊆ R := mem_powerset.1 hQR
  obtain ⟨ρ, hρ, hρQ⟩ : ∃ ρ ∈ R, ρ ∉ Q := by
    by_contra! h
    exact none X₀ hXW hX₀ (hXQ.trans (hQR.antisymm h))
  have start : ∃ H a, Stage G row W R Q ρ H ∅ a := by
    refine ⟨({X | X ⊆ W ∧ IsPartial G row X ∧ X.image row = Q} : Finset (Finset V)), id,
      ⟨X₀, by simp [hXW, hX₀, hXQ]⟩, fun X hX => (mem_filter.1 hX).2.2.1,
      fun X hX => (mem_filter.1 hX).2.1, fun X hX => (mem_filter.1 hX).2.2.2,
      fun _ _ => empty_subset _, by simp, fun X hX v hv hvR _ hvX => ?_⟩
    obtain ⟨-, hXW, hX, hXQ⟩ := mem_filter.1 hX
    have sub : put row X v ⊆ W := by
      intro x hx
      obtain rfl | ⟨hx, -⟩ := mem_put.1 hx
      exacts [hv, hXW hx]
    have hvQ : row v ∈ Q := by
      by_contra h
      have := largest (insert (row v) Q) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hvR hQR),
        hQQ.trans (subset_insert _ _), _, sub, hX.put hvX, by rw [image_put, hXQ]⟩)
      rw [card_insert_of_notMem h] at this
      omega
    refine ⟨fun h => hρQ (h ▸ hvQ), by simp, mem_filter.2 ⟨mem_univ _, sub, hX.put hvX, ?_⟩⟩
    rw [image_put, hXQ, insert_eq_of_mem hvQ]
  -- a largest set `Y`
  obtain ⟨Y, hY, max⟩ := exists_max_image
    ({Y | ∃ H a, Stage G row W R Q ρ H Y a} : Finset (Finset V)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, start⟩⟩
  obtain ⟨-, H, a, st⟩ := mem_filter.1 hY
  have covered : ∀ v ∈ W, row v = ρ ∨ row v ∈ Y.image row →
      ∃ y ∈ Y, G.Adj v y ∨ G.Adj v (a y) := by
    intro v hv hrow
    by_contra! h
    obtain ⟨H', Y', a', lt, st'⟩ := st.extend hQR hρ hv hrow h
    exact lt.not_ge (max Y' (mem_filter.2 ⟨mem_univ _, H', a', st'⟩))
  obtain ⟨X, hX⟩ := st.nonempty
  refine ⟨X, Y, a, st.marked X hX, st.isPartial X hX, (st.rows X hX).symm ▸ hQQ,
    (st.rows X hX).symm ▸ hQR, st.subset X hX, ?_, st.center, fun v hv h => covered v hv (.inr h)⟩
  obtain ⟨v, hv, hvρ⟩ := hR ρ hρ
  obtain ⟨y, hy, -⟩ := covered v hv (.inl hvρ)
  exact ⟨y, hy⟩

end Prescribed
