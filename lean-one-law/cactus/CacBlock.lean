import CacFew

/-!
# Theorem 6.1, part 3 with the number of independent cycles

A graph that is not a cactus has at least two independent cycles.
-/

namespace Cactus
open SimpleGraph

section
variable {V : Type*} [Finite V]

lemma beta_nonneg (T : SimpleGraph V) : 0 ≤ beta T := by
  have h := beta_mono_aux _ (bot_le : (⊥ : SimpleGraph V) ≤ T) rfl
  have h1 : Nat.card V ≤ Nat.card (⊥ : SimpleGraph V).ConnectedComponent :=
    comp_le (f := id) (fun x y h => h.elim) Function.surjective_id
  unfold beta
  omega

/-- an edge of a cycle can be deleted -/
lemma beta_delete {T : SimpleGraph V} {u x y : V} {p : T.Walk u u} (hp : p.IsCycle)
    (he : s(x, y) ∈ p.edges) : beta (T.deleteEdges {s(x, y)}) + 1 ≤ beta T := by
  obtain ⟨hxy, hr⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.2 ⟨u, p, hp, he⟩
  have hr : (T.deleteEdges {s(x, y)}).Reachable x y := hr
  have hc : Nat.card (T.deleteEdges {s(x, y)}).ConnectedComponent
      ≤ Nat.card T.ConnectedComponent := by
    refine comp_le (f := (T.deleteEdges {s(x, y)}).connectedComponentMk) (fun a b h => ?_)
      fun K => K.exists_rep
    by_cases h' : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ConnectedComponent.sound hr
      · exact ConnectedComponent.sound hr.symm
    · exact ConnectedComponent.sound (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨h, h'⟩))
  have h1 : (T.deleteEdges {s(x, y)}).edgeSet.ncard = T.edgeSet.ncard - 1 := by
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem (T.mem_edgeSet.2 hxy)]
  have h2 := (Set.ncard_pos (Set.toFinite T.edgeSet)).2 ⟨_, T.mem_edgeSet.2 hxy⟩
  unfold beta
  omega

/-- a graph that is not a cactus has at least two independent cycles -/
theorem two_le_beta {T : SimpleGraph V} (h : ¬ IsCactus T) : 2 ≤ beta T := by
  unfold IsCactus at h
  push Not at h
  obtain ⟨u, v, p, q, hp, hq, e, he, he', e', h1, h2⟩ := h
  induction e' with
  | _ x y =>
  have b1 := beta_delete hp h1
  have hq' : ∀ e ∈ q.edges, e ∈ (T.deleteEdges {s(x, y)}).edgeSet := fun e h => by
    rw [edgeSet_deleteEdges]
    exact ⟨q.edges_subset_edgeSet h, fun h' => h2 (h' ▸ h)⟩
  induction e with
  | _ a b =>
  have b2 := beta_delete (hq.transfer hq') (x := a) (y := b) (by rwa [Walk.edges_transfer])
  have := beta_nonneg ((T.deleteEdges {s(x, y)}).deleteEdges {s(a, b)})
  omega

end

open Finset
open scoped Classical

/-- **Theorem 6.1, part 3**: in a minimal system let a part `B` with at least two rows share only the row
`c` with the rest. Then the row graph of `B` has at least two independent cycles. -/
theorem minimal_blocks {I : Type*} [Fintype I] {G : SimpleGraph (I × Fin (2 * 2))} (h : Minimal G)
    (B C : Finset I) (c : I) (cover : B ∪ C = univ) (share : B ∩ C = {c}) (two : 2 ≤ B.card)
    (sep : ∀ i ∈ B, i ≠ c → ∀ j ∈ C, j ≠ c → ∀ a b, ¬ G.Adj (i, a) (j, b)) :
    2 ≤ beta (Thick.rowsOf (sub G B)) :=
  two_le_beta ((minimal_structure h).2.1 B C c cover share sep two)

end Cactus

#print axioms Cactus.minimal_blocks
