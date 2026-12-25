module

public import ConstantTen.Main
public import ConstantNine.Copies

@[expose] public section

/-! # The published definitions -/

namespace ConstantNine

open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open Function (update update_self update_of_ne)
open Transversals (V State full allStates component Joined put)
open ConstantTen (Closed graph mem_graph graph_mem exists_graph graph_update cross bl_eq_empty)

variable {n d : ℕ}

noncomputable section

open scoped Classical in
theorem component_count (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) (X : State n d) (hX : X ∈ full (allStates G)) :
    ((d : ℝ) / 9) ^ n ≤ #(component G X) := by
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
  refine (count hn (Fintype.card_fin n) hF hne).trans (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn graph (fun f hf ↦ (mem f).1 hf) fun f _ g _ e ↦ ?_
  funext i
  exact (mem_graph.1 (e ▸ mem_graph.2 rfl : ((i, f i) : V n d) ∈ graph g)).symm

open scoped Classical in
theorem uniform_count (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) : ((d : ℝ) / 9) ^ n ≤ transversalCount n d G := by
  obtain ⟨X, hX⟩ := Transversals.full_exists hd hdeg (Transversals.allStates_closed G)
    (Transversals.allStates_nonempty G)
  refine (component_count hn hd G hdeg X hX).trans (Nat.cast_le.2 ?_)
  rw [← Transversals.allStates_count]
  exact card_le_card (filter_subset _ _)

open scoped Classical in
/-- The bound for families that are closed under writing free labels, in the terms of Mathlib. -/
theorem closed_count (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F) :
    ((d : ℝ) / 9) ^ n ≤ #F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hF.card_pos
  have hC : Closed (cross G) d F :=
    { pos := hd
      size := Fintype.card_fin _
      rows := fun u v e ↦ e.2
      degree := fun v ↦ (card_le_card fun w hw ↦ by
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw.1).trans (hdeg v)
      indep := fun f hf i j e ↦ hind f hf i j e.2 e.1
      move := fun f hf v hv ↦ hmove f hf v.1 v.2 fun j hj e ↦
        bl_eq_empty.1 hv j ⟨e, hj.symm⟩ }
  exact count hn (Fintype.card_fin n) hC hF

open scoped Classical in
theorem uniform_count' (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) : ((d : ℝ) / 9) ^ n ≤
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  have hdeg' : ∀ v, #{w | (cross G).Adj v w} ≤ d := fun v ↦ (card_le_card fun w hw ↦ by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.1).trans (hdeg v)
  obtain ⟨X, hX⟩ := Transversals.full_exists (G := cross G) hd
    (fun v ↦ by convert hdeg' v using 1)
    (Transversals.allStates_closed (cross G)) (Transversals.allStates_nonempty (cross G))
  obtain ⟨f, rfl⟩ := exists_graph hX
  refine closed_count hd G hdeg _ ⟨f, ?_⟩ (fun f hf ↦ (mem_filter.1 hf).2) fun f hf i a ha ↦ ?_
  · exact mem_filter.2 ⟨mem_univ _, fun i j hij e ↦ graph_mem.1 hX i j ⟨e, hij⟩⟩
  · have h1 := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _, fun j k hjk e ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [update_self, update_of_ne hjk.symm] at e
      exact ha k hjk.symm e
    · rw [update_of_ne hj] at e
      by_cases hk : k = i
      · subst hk
        rw [update_self] at e
        exact ha j hj e.symm
      · rw [update_of_ne hk] at e
        exact h1 j k hjk e

end

end ConstantNine
