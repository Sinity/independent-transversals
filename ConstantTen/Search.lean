module

public import ConstantTen.Basic

@[expose] public section

/-!
# The search for marked labels

`P` is a set of marked labels. Starting from `X`, moves that only install marked labels reach a
transversal with a certificate for the rows that are still without a mark: rows `S` and marked
labels `A`, the centres, such that the marked labels in the rows of `S` all have a neighbour among
the centres and the labels chosen in `S`. The proof is the one of `Transversals.obstruction`; here
the certificate also says that every centre has a blocker and that the blockers of different
centres are different.
-/

namespace ConstantTen

open Finset Function

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F H : Finset (ι → κ)}
  {P A : Finset (ι × κ)} {X Y x : ι → κ} {R S : Finset ι}

/-- The rows whose label is not marked. -/
def unmarked (P : Finset (ι × κ)) (Y : ι → κ) : Finset ι := {i | (i, Y i) ∉ P}

omit [Fintype κ] in
@[simp] theorem mem_unmarked {i : ι} : i ∈ unmarked P Y ↔ (i, Y i) ∉ P := by simp [unmarked]

omit [Fintype κ] in
theorem unmarked_update {v : ι × κ} (hv : v ∈ P) :
    unmarked P (update Y v.1 v.2) = (unmarked P Y).erase v.1 := by
  ext i
  by_cases e : i = v.1
  · subst e; simp [hv]
  · simp [e]

/-- `S` and `A` as above for all members of the family `H`, which agree on `S`. -/
structure Stage (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (F : Finset (ι → κ))
    (P : Finset (ι × κ)) (X : ι → κ) (R S : Finset ι) (A : Finset (ι × κ)) (x : ι → κ)
    (H : Finset (ι → κ)) : Prop where
  live : H.Nonempty
  mem : ∀ Y ∈ H, Y ∈ F
  unm : ∀ Y ∈ H, unmarked P Y = R
  keep : ∀ Y ∈ H, ∀ i ∈ R, Y i = X i
  sub : R ⊆ S
  marked : A ⊆ P
  fix : ∀ Y ∈ H, ∀ i ∈ S, Y i = x i
  blocks : ∀ Y ∈ H, ∀ j, (j ∈ S ∧ j ∉ R) ↔ ∃ a ∈ A, G.Adj a (j, Y j)
  uniq : ∀ Y ∈ H, ∀ j, ∀ a ∈ A, ∀ a' ∈ A, G.Adj a (j, Y j) → G.Adj a' (j, Y j) → a = a'
  blocked : ∀ Y ∈ H, ∀ a ∈ A, (bl G Y a).Nonempty
  move : ∀ Y ∈ H, ∀ v ∈ P, (∀ i ∈ S, ¬ G.Adj v (i, x i)) → (∀ a ∈ A, ¬ G.Adj v a) →
    bl G Y v = ∅ → v.1 ∉ S ∧ update Y v.1 v.2 ∈ H

theorem Stage.start (h : Closed G d F) (hX : X ∈ F) (P : Finset (ι × κ)) :
    ∃ R S A x H, Stage G F P X R S A x H := by
  let E : Finset (ι → κ) := {Y ∈ F | ∀ i ∈ unmarked P Y, Y i = X i}
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image E (fun Y ↦ #(unmarked P Y))
    ⟨X, mem_filter.2 ⟨hX, fun _ _ ↦ rfl⟩⟩
  obtain ⟨hZF, hZX⟩ := mem_filter.1 hZ
  let H : Finset (ι → κ) := {Y ∈ F | unmarked P Y = unmarked P Z ∧ ∀ i ∈ unmarked P Z, Y i = X i}
  have hH (Y) (hY : Y ∈ H) : Y ∈ F ∧ unmarked P Y = unmarked P Z ∧
    ∀ i ∈ unmarked P Z, Y i = X i := mem_filter.1 hY
  refine ⟨unmarked P Z, unmarked P Z, ∅, X, H, ⟨Z, mem_filter.2 ⟨hZF, rfl, hZX⟩⟩,
    fun Y hY ↦ (hH Y hY).1, fun Y hY ↦ (hH Y hY).2.1, fun Y hY ↦ (hH Y hY).2.2, Subset.rfl,
    empty_subset _, fun Y hY ↦ (hH Y hY).2.2, by simp, by simp, by simp, ?_⟩
  intro Y hY v hv _ _ hfree
  obtain ⟨hYF, hYu, hYX⟩ := hH Y hY
  have hnew := h.move Y hYF v hfree
  have hu : unmarked P (update Y v.1 v.2) = (unmarked P Z).erase v.1 := by
    rw [unmarked_update hv, hYu]
  have hkeep : ∀ i ∈ (unmarked P Z).erase v.1, update Y v.1 v.2 i = X i := fun i hi ↦ by
    rw [update_of_ne (ne_of_mem_erase hi)]
    exact hYX i (mem_of_mem_erase hi)
  have hvZ : v.1 ∉ unmarked P Z := fun hmem ↦ by
    have := hmin (update Y v.1 v.2) (mem_filter.2 ⟨hnew, by rwa [hu]⟩)
    rw [hu] at this
    exact absurd (card_erase_lt_of_mem hmem) this.not_gt
  rw [erase_eq_of_notMem hvZ] at hu hkeep
  exact ⟨hvZ, mem_filter.2 ⟨hnew, hu, hkeep⟩⟩

omit [Fintype κ] in
/-- Add a centre with all its blockers, chosen with as few blockers as possible. -/
theorem Stage.extend (st : Stage G F P X R S A x H) {a : ι × κ} (ha : a ∈ P)
    (haS : a.1 ∈ S) (hax : ∀ i ∈ S, ¬ G.Adj a (i, x i)) (haA : ∀ a' ∈ A, ¬ G.Adj a a') :
    ∃ S' A' x' H', #S < #S' ∧ Stage G F P X R S' A' x' H' := by
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image H (fun Y ↦ #(bl G Y a)) st.live
  let B := bl G Z a
  have hB : B.Nonempty := ne_empty_iff_nonempty.1 fun e ↦ (st.move Z hZ a ha hax haA e).1 haS
  have hBS (j) (hj : j ∈ B) : j ∉ S := fun hjS ↦ hax j hjS (st.fix Z hZ j hjS ▸ mem_bl.1 hj)
  let H' : Finset (ι → κ) := {Y ∈ H | bl G Y a = B ∧ ∀ j ∈ B, Y j = Z j}
  have hH' (Y) (hY : Y ∈ H') : Y ∈ H ∧ bl G Y a = B ∧ ∀ j ∈ B, Y j = Z j := mem_filter.1 hY
  have adj (Y) (hY : Y ∈ H') (j) : G.Adj a (j, Y j) ↔ j ∈ B := by rw [← (hH' Y hY).2.1, mem_bl]
  have old (Y) (hY : Y ∈ H') (j) (hj : j ∈ B) : ∀ a' ∈ A, ¬ G.Adj a' (j, Y j) := fun a' ha' e ↦
    hBS j hj ((st.blocks Y (hH' Y hY).1 j).2 ⟨a', ha', e⟩).1
  refine ⟨S ∪ B, insert a A, Z, H', ?_, ⟨Z, mem_filter.2 ⟨hZ, rfl, fun _ _ ↦ rfl⟩⟩,
    fun Y hY ↦ st.mem Y (hH' Y hY).1, fun Y hY ↦ st.unm Y (hH' Y hY).1,
    fun Y hY ↦ st.keep Y (hH' Y hY).1, st.sub.trans subset_union_left,
    insert_subset ha st.marked, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_right.2 hBS)]
    exact Nat.lt_add_of_pos_right (card_pos.2 hB)
  · intro Y hY i hi
    rcases mem_union.1 hi with hi | hi
    · rw [st.fix Y (hH' Y hY).1 i hi, st.fix Z hZ i hi]
    · exact (hH' Y hY).2.2 i hi
  · intro Y hY j
    rw [exists_mem_insert, adj Y hY, ← st.blocks Y (hH' Y hY).1, mem_union]
    have := fun hj : j ∈ B ↦ fun hR ↦ hBS j hj (st.sub hR)
    tauto
  · intro Y hY j b hb b' hb' e e'
    rcases mem_insert.1 hb with rfl | hbA <;> rcases mem_insert.1 hb' with rfl | hbA'
    · rfl
    · exact (old Y hY j ((adj Y hY j).1 e) b' hbA' e').elim
    · exact (old Y hY j ((adj Y hY j).1 e') b hbA e).elim
    · exact st.uniq Y (hH' Y hY).1 j b hbA b' hbA' e e'
  · intro Y hY b hb
    rcases mem_insert.1 hb with rfl | hb
    · rwa [(hH' Y hY).2.1]
    · exact st.blocked Y (hH' Y hY).1 b hb
  · intro Y hY v hv hvx hvA hfree
    obtain ⟨hYH, hYB, hYZ⟩ := hH' Y hY
    obtain ⟨hvS, hput⟩ := st.move Y hYH v hv
      (fun i hi ↦ st.fix Z hZ i hi ▸ hvx i (mem_union_left _ hi))
      (fun a' ha' ↦ hvA a' (mem_insert_of_mem ha')) hfree
    have hva : ¬ G.Adj a v := fun e ↦ hvA a (mem_insert_self _ _) e.symm
    have hbl : bl G (update Y v.1 v.2) a = B.erase v.1 := by
      rw [← hYB]
      ext j
      by_cases e : j = v.1
      · subst e; simp [hva]
      · simp [e]
    have hvB : v.1 ∉ B := fun hmem ↦ by
      have := hmin _ hput
      rw [hbl] at this
      exact absurd (card_erase_lt_of_mem hmem) this.not_gt
    rw [erase_eq_of_notMem hvB] at hbl
    refine ⟨fun hmem ↦ (mem_union.1 hmem).elim hvS hvB, mem_filter.2 ⟨hput, hbl, fun j hj ↦ ?_⟩⟩
    have hjv : j ≠ v.1 := by rintro rfl; exact hvB hj
    rw [update_of_ne hjv]
    exact hYZ j hj

/-- The certificate for the unmarked rows of `Y`. -/
structure Certificate (G : SimpleGraph (ι × κ)) (P : Finset (ι × κ)) (Y : ι → κ)
    (S : Finset ι) (A : Finset (ι × κ)) : Prop where
  sub : unmarked P Y ⊆ S
  marked : A ⊆ P
  blocks : ∀ j, (j ∈ S ∧ j ∉ unmarked P Y) ↔ ∃ a ∈ A, G.Adj a (j, Y j)
  uniq : ∀ j, ∀ a ∈ A, ∀ a' ∈ A, G.Adj a (j, Y j) → G.Adj a' (j, Y j) → a = a'
  blocked : ∀ a ∈ A, ∃ j, G.Adj a (j, Y j)
  cover : ∀ v ∈ P, v.1 ∈ S → (∃ i ∈ S, G.Adj v (i, Y i)) ∨ ∃ a ∈ A, G.Adj v a

theorem Closed.search (h : Closed G d F) (hX : X ∈ F) (P : Finset (ι × κ)) :
    ∃ Y ∈ F, (∀ i ∈ unmarked P Y, Y i = X i) ∧ ∃ S A, Certificate G P Y S A := by
  classical
  obtain ⟨R, S₀, A₀, x₀, H₀, st₀⟩ := Stage.start h hX P
  let C : Finset (Finset ι) := {S | ∃ A x H, Stage G F P X R S A x H}
  obtain ⟨S, hS, hmax⟩ := exists_max_image C card
    ⟨S₀, mem_filter.2 ⟨mem_univ _, A₀, x₀, H₀, st₀⟩⟩
  obtain ⟨A, x, H, st⟩ := (mem_filter.1 hS).2
  obtain ⟨Y, hY⟩ := st.live
  have hu := st.unm Y hY
  refine ⟨Y, st.mem Y hY, hu ▸ st.keep Y hY, S, A, hu ▸ st.sub, st.marked,
    hu ▸ st.blocks Y hY, st.uniq Y hY, fun a ha ↦ ?_, fun v hv hvS ↦ ?_⟩
  · obtain ⟨j, hj⟩ := st.blocked Y hY a ha
    exact ⟨j, mem_bl.1 hj⟩
  · by_contra! hcon
    obtain ⟨S', A', x', H', hlt, st'⟩ := st.extend hv hvS
      (fun i hi ↦ st.fix Y hY i hi ▸ hcon.1 i hi) hcon.2
    exact hlt.not_ge (hmax S' (mem_filter.2 ⟨mem_univ _, A', x', H', st'⟩))

end ConstantTen
