module

public import ConstantTen.Search

@[expose] public section

/-!
# The search in a fixed order

`P` is a set of marked labels, `S` a set of rows and `T` a set of labels. A label is uncovered if
its row is in `S` and it has no neighbour in `T`. A step takes the first marked uncovered label `a`
in the order given by `ord`, adds `a` and a set `Q` of marked neighbours of `a` in new rows to `T`,
and adds the rows of `Q` to `S`. The search ends when no uncovered label is marked.
-/

namespace ConstantNine

open Finset Function ConstantTen

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F H : Finset (ι → κ)}
  {P T Q : Finset (ι × κ)} {X : ι → κ} {R S : Finset ι} {a : ι × κ}

/-- The labels in the rows of `S` without a neighbour in `T`. -/
def uncovered (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (S : Finset ι) (T : Finset (ι × κ)) :
    Finset (ι × κ) := {v | v.1 ∈ S ∧ ∀ x ∈ T, ¬ G.Adj v x}

@[simp] theorem mem_uncovered {v : ι × κ} :
    v ∈ uncovered G S T ↔ v.1 ∈ S ∧ ∀ x ∈ T, ¬ G.Adj v x := by simp [uncovered]

/-- The uncovered labels before `a`. -/
def before (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (ord : ι × κ → ℕ) (S : Finset ι)
    (T : Finset (ι × κ)) (a : ι × κ) : Finset (ι × κ) := {v ∈ uncovered G S T | ord v < ord a}

/-- The part of a step that does not depend on the marks. -/
structure Step (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (S : Finset ι) (T : Finset (ι × κ))
    (a : ι × κ) (Q : Finset (ι × κ)) : Prop where
  mem : a ∈ uncovered G S T
  nonempty : Q.Nonempty
  adj : ∀ x ∈ Q, G.Adj a x
  inj : Set.InjOn Prod.fst (Q : Set (ι × κ))
  out : ∀ x ∈ Q, x.1 ∉ S

/-- The search from `S` and `T` can come to an end. -/
inductive Run (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (ord : ι × κ → ℕ)
    (P : Finset (ι × κ)) : Finset ι → Finset (ι × κ) → Prop
  | stop {S : Finset ι} {T : Finset (ι × κ)} (h : Disjoint P (uncovered G S T)) : Run G ord P S T
  | step {S : Finset ι} {T : Finset (ι × κ)} {a : ι × κ} {Q : Finset (ι × κ)} (h : Step G S T a Q) (hP : insert a Q ⊆ P)
      (hb : Disjoint P (before G ord S T a))
      (hr : Run G ord P (S ∪ Q.image Prod.fst) (T ∪ insert a Q)) : Run G ord P S T

/-- A family of transversals in which the search takes place. -/
structure Stage (F : Finset (ι → κ)) (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj]
    (P : Finset (ι × κ)) (X : ι → κ) (R S : Finset ι) (T : Finset (ι × κ))
    (H : Finset (ι → κ)) : Prop where
  live : H.Nonempty
  mem : ∀ Y ∈ H, Y ∈ F
  unm : ∀ Y ∈ H, unmarked P Y = R
  keep : ∀ Y ∈ H, ∀ i ∈ R, Y i = X i
  sub : R ⊆ S
  fix : ∀ Y ∈ H, ∀ i ∈ S, (i, Y i) ∈ T
  move : ∀ Y ∈ H, ∀ v ∈ P, (∀ x ∈ T, ¬ G.Adj v x) → bl G Y v = ∅ →
    v.1 ∉ S ∧ update Y v.1 v.2 ∈ H

theorem Stage.start (h : Closed G d F) (hX : X ∈ F) (P : Finset (ι × κ)) :
    ∃ R H, Stage F G P X R R (R.image fun i ↦ (i, X i)) H := by
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image ({Y ∈ F | ∀ i ∈ unmarked P Y, Y i = X i} : Finset _)
    (fun Y ↦ #(unmarked P Y)) ⟨X, mem_filter.2 ⟨hX, fun _ _ ↦ rfl⟩⟩
  obtain ⟨hZF, hZX⟩ := mem_filter.1 hZ
  let H : Finset (ι → κ) := {Y ∈ F | unmarked P Y = unmarked P Z ∧ ∀ i ∈ unmarked P Z, Y i = X i}
  have hH (Y) (hY : Y ∈ H) : Y ∈ F ∧ unmarked P Y = unmarked P Z ∧
    ∀ i ∈ unmarked P Z, Y i = X i := mem_filter.1 hY
  refine ⟨unmarked P Z, H, ⟨Z, mem_filter.2 ⟨hZF, rfl, hZX⟩⟩,
    fun Y hY ↦ (hH Y hY).1, fun Y hY ↦ (hH Y hY).2.1, fun Y hY ↦ (hH Y hY).2.2, Subset.rfl,
    fun Y hY i hi ↦ mem_image.2 ⟨i, hi, by rw [(hH Y hY).2.2 i hi]⟩, ?_⟩
  intro Y hY v hv _ hfree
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

/-- Every marked uncovered label can be the next centre. -/
theorem Stage.extend (st : Stage F G P X R S T H) (ha : a ∈ P) (haU : a ∈ uncovered G S T) :
    ∃ Q H', Step G S T a Q ∧ Q ⊆ P ∧
      Stage F G P X R (S ∪ Q.image Prod.fst) (T ∪ insert a Q) H' := by
  obtain ⟨haS, haT⟩ := mem_uncovered.1 haU
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image H (fun Y ↦ #(bl G Y a)) st.live
  let B := bl G Z a
  have hB : B.Nonempty := ne_empty_iff_nonempty.1 fun e ↦ (st.move Z hZ a ha haT e).1 haS
  have hBS (j) (hj : j ∈ B) : j ∉ S := fun hjS ↦ haT _ (st.fix Z hZ j hjS) (mem_bl.1 hj)
  let H' : Finset (ι → κ) := {Y ∈ H | bl G Y a = B ∧ ∀ j ∈ B, Y j = Z j}
  have hH' (Y) (hY : Y ∈ H') : Y ∈ H ∧ bl G Y a = B ∧ ∀ j ∈ B, Y j = Z j := mem_filter.1 hY
  let Q : Finset (ι × κ) := B.image fun j ↦ (j, Z j)
  have hQ (x) (hx : x ∈ Q) : x.1 ∈ B ∧ x.2 = Z x.1 := by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact ⟨hj, rfl⟩
  have hrow : Q.image Prod.fst = B := by
    rw [image_image]; exact image_id
  refine ⟨Q, H', ⟨haU, hB.image _, fun x hx ↦ ?_, fun x hx y hy e ↦ ?_,
    fun x hx ↦ hBS _ (hQ x hx).1⟩, fun x hx ↦ ?_, ⟨Z, mem_filter.2 ⟨hZ, rfl, fun _ _ ↦ rfl⟩⟩,
    fun Y hY ↦ st.mem Y (hH' Y hY).1, fun Y hY ↦ st.unm Y (hH' Y hY).1,
    fun Y hY ↦ st.keep Y (hH' Y hY).1, st.sub.trans subset_union_left, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact mem_bl.1 hj
  · refine Prod.ext e ?_
    rw [(hQ x hx).2, (hQ y hy).2, e]
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have : j ∉ unmarked P Z := fun hu ↦ hBS j hj (st.sub (st.unm Z hZ ▸ hu))
    simpa using this
  · intro Y hY i hi
    rw [hrow] at hi
    rcases mem_union.1 hi with hi | hi
    · exact mem_union_left _ (st.fix Y (hH' Y hY).1 i hi)
    · rw [(hH' Y hY).2.2 i hi]
      exact mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  · intro Y hY v hv hvT hfree
    obtain ⟨hYH, hYB, hYZ⟩ := hH' Y hY
    obtain ⟨hvS, hput⟩ := st.move Y hYH v hv (fun x hx ↦ hvT x (mem_union_left _ hx)) hfree
    have hva : ¬ G.Adj a v := fun e ↦
      hvT a (mem_union_right _ (mem_insert_self _ _)) e.symm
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
    rw [hrow]
    refine ⟨fun hmem ↦ (mem_union.1 hmem).elim hvS hvB, mem_filter.2 ⟨hput, hbl, fun j hj ↦ ?_⟩⟩
    have hjv : j ≠ v.1 := by rintro rfl; exact hvB hj
    rw [update_of_ne hjv]
    exact hYZ j hj

theorem Step.card_lt (h : Step G S T a Q) : #(S ∪ Q.image Prod.fst)ᶜ < #Sᶜ := by
  obtain ⟨x, hx⟩ := h.nonempty
  refine card_lt_card (compl_ssubset_compl.2 ?_)
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun e ↦ h.out x hx ?_⟩
  rw [e]
  exact mem_union_right _ (mem_image_of_mem _ hx)

theorem Stage.run (ord : ι × κ → ℕ) {S : Finset ι} {T : Finset (ι × κ)} {H : Finset (ι → κ)}
    (st : Stage F G P X R S T H) : Run G ord P S T := by
  by_cases hU : (P ∩ uncovered G S T).Nonempty
  swap
  · exact .stop (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hU))
  obtain ⟨a, ha, hmin⟩ := exists_min_image _ ord hU
  obtain ⟨haP, haU⟩ := mem_inter.1 ha
  obtain ⟨Q, H', hs, hQ, st'⟩ := st.extend haP haU
  refine .step hs (insert_subset haP hQ) (disjoint_left.2 fun v hv hb ↦ ?_) (st'.run ord)
  obtain ⟨h1, h2⟩ := mem_filter.1 hb
  exact (hmin v (mem_inter.2 ⟨hv, h1⟩)).not_gt h2
termination_by #Sᶜ
decreasing_by exact hs.card_lt

/-- **The search.** Moves that only install marked labels lead from `X` to a transversal `Y` such
that the search from the rows of `Y` without a mark comes to an end. -/
theorem search (h : Closed G d F) (hX : X ∈ F) (ord : ι × κ → ℕ) (P : Finset (ι × κ)) :
    ∃ Y ∈ F, (∀ i ∈ unmarked P Y, Y i = X i) ∧
      Run G ord P (unmarked P Y) ((unmarked P Y).image fun i ↦ (i, X i)) := by
  obtain ⟨R, H, st⟩ := Stage.start h hX P
  obtain ⟨Y, hY⟩ := st.live
  have hu := st.unm Y hY
  exact ⟨Y, st.mem Y hY, hu ▸ st.keep Y hY, hu ▸ st.run ord⟩

end ConstantNine
