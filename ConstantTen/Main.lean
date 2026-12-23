module

public import Transversals.Component
public import Transversals.Existence
public import ConstantTen.Copies

@[expose] public section

/-!
# The count in the published definitions

At least `(d / 10) ^ n` independent transversals, in total and in every component under changes in
one row.
-/

namespace ConstantTen

open Finset Function OMA.S_independent_transversals_count_at_twice_maximum_degree
open Transversals (V State full allStates component Joined put)

variable {n d : ℕ}

noncomputable section

/-- The graph of a choice of labels. -/
def graph (f : Fin n → Fin (2 * d)) : State n d := univ.image fun i ↦ (i, f i)

theorem mem_graph {f : Fin n → Fin (2 * d)} {v : V n d} : v ∈ graph f ↔ f v.1 = v.2 := by
  simp [graph, Prod.ext_iff]

open scoped Classical in
theorem graph_mem {G : SimpleGraph (V n d)} {f : Fin n → Fin (2 * d)} :
    graph f ∈ full (allStates G) ↔ ∀ i j, ¬ G.Adj (i, f i) (j, f j) := by
  have hc : #(graph f) = n := by
    rw [graph, card_image_of_injective _ fun _ _ e ↦ (Prod.mk.inj e).1, card_univ, Fintype.card_fin]
  have hi : Set.InjOn Prod.fst (graph f : Set (V n d)) := fun a ha b hb e ↦ by
    rw [mem_coe, mem_graph] at ha hb
    exact Prod.ext e (by rw [← ha, ← hb, e])
  simp only [full, allStates, mem_filter, mem_univ, true_and, hc, hi, and_true]
  constructor
  · exact fun h i j ↦ h _ (mem_graph.2 rfl) _ (mem_graph.2 rfl)
  · rintro h ⟨i, a⟩ ha ⟨j, b⟩ hb
    rw [mem_graph] at ha hb
    simp only at ha hb
    exact ha ▸ hb ▸ h i j

theorem exists_graph {G : SimpleGraph (V n d)} {X : State n d} (hX : X ∈ full (allStates G)) :
    ∃ f, graph f = X := by
  obtain ⟨h1, hc⟩ := mem_filter.1 hX
  have hi : Set.InjOn Prod.fst (X : Set (V n d)) := (Transversals.allStates_closed G).inj X h1
  have hs : X.image Prod.fst = univ := by
    rw [← card_eq_iff_eq_univ, card_image_of_injOn hi, hc, Fintype.card_fin]
  have hr (i : Fin n) : ∃ a, (i, a) ∈ X := by
    obtain ⟨⟨j, a⟩, hv, e⟩ := mem_image.1 (hs ▸ mem_univ i)
    exact ⟨a, (show j = i from e) ▸ hv⟩
  choose f hf using hr
  refine ⟨f, eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_⟩
  · rw [mem_graph] at hv
    have := hf v.1
    rwa [hv] at this
  · rw [hc, graph, card_image_of_injective _ fun _ _ e ↦ (Prod.mk.inj e).1, card_univ,
      Fintype.card_fin]

theorem graph_update (f : Fin n → Fin (2 * d)) (v : V n d) :
    graph (update f v.1 v.2) = put (graph f) v := by
  ext w
  simp only [mem_graph, put, mem_insert, mem_filter]
  by_cases e : w.1 = v.1
  · rw [e, update_self]
    simp [Prod.ext_iff, e, eq_comm]
  · rw [update_of_ne e]
    simp [Prod.ext_iff, e]

/-- `G` without the edges inside rows. -/
def cross (G : SimpleGraph (V n d)) : SimpleGraph (V n d) where
  Adj u v := G.Adj u v ∧ u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

open scoped Classical in
/-- **Uniform count within a component.** For every independent transversal `X`, at least
`(d / 10) ^ n` are reached from it by changing one row at a time, always through independent
transversals. -/
theorem _root_.Transversals.component_count_ten (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) (X : State n d) (hX : X ∈ full (allStates G)) :
    ((d : ℝ) / 10) ^ n ≤ #(component G X) := by
  let F : Finset (Fin n → Fin (2 * d)) := {f | graph f ∈ component G X}
  have mem (f) : f ∈ F ↔ graph f ∈ component G X := by simp [F]
  have ind (f) (hf : f ∈ F) : ∀ i j, ¬ G.Adj (i, f i) (j, f j) :=
    graph_mem.1 (mem_filter.1 ((mem f).1 hf)).1
  have hF : Closed (cross G) d F :=
    { pos := hd
      size := Fintype.card_fin _
      rows := fun u v e ↦ e.2
      degree := fun v ↦ (card_le_card fun w hw ↦ by
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw.1).trans (hdeg v)
      indep := fun f hf i j e ↦ ind f hf i j e.1
      move := fun f hf v hv ↦ by
        have hfree (j) (hj : v.1 ≠ j) : ¬ G.Adj v (j, f j) := fun e ↦
          bl_eq_empty.1 hv j ⟨e, hj⟩
        have hmem : graph (update f v.1 v.2) ∈ full (allStates G) := by
          refine graph_mem.2 fun i j ↦ ?_
          by_cases hi : i = v.1 <;> by_cases hj : j = v.1
          · rw [hi, hj]
            exact G.irrefl
          · rw [hi, update_self, update_of_ne hj]
            exact hfree j (Ne.symm hj)
          · rw [hj, update_self, update_of_ne hi]
            exact fun e ↦ hfree i (Ne.symm hi) e.symm
          · rw [update_of_ne hi, update_of_ne hj]
            exact ind f hf i j
        rw [mem, component, mem_filter]
        refine ⟨hmem, ?_⟩
        rw [graph_update] at hmem ⊢
        exact Joined.move v (mem_filter.1 ((mem f).1 hf)).2 hmem }
  have hne : F.Nonempty := by
    obtain ⟨f, rfl⟩ := exists_graph hX
    exact ⟨f, (mem f).2 (mem_filter.2 ⟨hX, Joined.start hX⟩)⟩
  refine (hF.count hn (Fintype.card_fin n) hne).trans (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn graph (fun f hf ↦ (mem f).1 hf) fun f _ g _ e ↦ ?_
  funext i
  exact (mem_graph.1 (e ▸ mem_graph.2 rfl : ((i, f i) : V n d) ∈ graph g)).symm

open scoped Classical in
/-- **Uniform count.** With `n ≥ 1` rows of `2 * d` labels and maximum degree at most `d` there are
at least `(d / 10) ^ n` independent transversals. -/
theorem _root_.Transversals.uniform_count_ten (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) : ((d : ℝ) / 10) ^ n ≤ transversalCount n d G := by
  obtain ⟨X, hX⟩ := Transversals.full_exists hd hdeg (Transversals.allStates_closed G)
    (Transversals.allStates_nonempty G)
  refine (Transversals.component_count_ten hn hd G hdeg X hX).trans (Nat.cast_le.2 ?_)
  rw [← Transversals.allStates_count]
  exact card_le_card (filter_subset _ _)

end

end ConstantTen
