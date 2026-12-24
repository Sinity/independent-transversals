module

public import FreeDefinitions
import Check
import CheckFree
import FreeLabel.BlockVariance
import FreeLabel.Criterion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Free labels, some systems with cycles

Theorem 6.4 of the paper "Two inequalities for counting independent transversals": `blocks_sum` is
the inequality (6.4), `blocks_row` gives one good row and `blocks_prod` the bound for the count. By
`oneRowOrBlock_of_partners` the condition holds if any two partners of a label that lie in different
rows are in conflict with each other. The definitions are in `Definitions.lean` and
`FreeDefinitions.lean`.
-/

public section

open Finset
open scoped Classical

universe u v

variable {R : Type u} {L : R → Type v}

/-- The conflicts between different rows. -/
private def crossGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph (Σ r, L r) where
  Adj x y := G.Adj x y ∧ x.1 ≠ y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private noncomputable def blockOf (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) :
    Option (crossGraph G).ConnectedComponent :=
  if InBlock G v then some ((crossGraph G).connectedComponentMk v) else none

private theorem blockOf_eq_some {G : SimpleGraph (Σ r, L r)} {v : Σ r, L r}
    {b : (crossGraph G).ConnectedComponent} (h : blockOf G v = some b) :
    InBlock G v ∧ (crossGraph G).connectedComponentMk v = b := by
  unfold blockOf at h
  split_ifs at h with h1
  exact ⟨h1, Option.some_inj.mp h⟩

private theorem isBlocks_blockOf {G : SimpleGraph (Σ r, L r)} (h : OneRowOrBlock G) :
    FreeLabel.IsBlocks G (blockOf G) where
  inside u v b hu hv huv := by
    obtain ⟨⟨S, huS, clique, closed⟩, hub⟩ := blockOf_eq_some hu
    obtain ⟨-, hvb⟩ := blockOf_eq_some hv
    have hr : (crossGraph G).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact (hub.trans hvb.symm)
    refine clique u huS v ?_ huv
    obtain ⟨p⟩ := hr
    clear hu hv huv hub hvb
    induction p with
    | nil => exact huS
    | cons hadj _ ih => exact ih (closed _ huS _ hadj.2.symm hadj.1)
  closed u v b hu huv hne := by
    obtain ⟨⟨S, huS, clique, closed⟩, hub⟩ := blockOf_eq_some hu
    rw [blockOf, ite_eq_left ⟨S, closed u huS v hne huv, clique, closed⟩, ← hub, Option.some_inj]
    exact SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (G := crossGraph G) ⟨huv.symm, hne⟩)
  one u v w hu huv huw hv hw := by
    refine (h u).elim (fun h ↦ h v w huv huw hv hw) fun h ↦ ?_
    rw [blockOf, ite_eq_left h] at hu
    exact absurd hu (Option.some_ne_none _)

theorem oneRowOrBlock_of_partners (G : SimpleGraph (Σ r, L r))
    (h : ∀ v u w, G.Adj v u → G.Adj v w → u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 ≠ w.1 → G.Adj u w) :
    OneRowOrBlock G := by
  intro v
  by_cases hone : ∀ u w, G.Adj v u → G.Adj v w → u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 = w.1
  · exact Or.inl hone
  push Not at hone
  obtain ⟨u, w, hvu, hvw, hu, hw, huw⟩ := hone
  have huw' := h v u w hvu hvw hu hw huw
  -- The block consists of the labels in conflict with `v`, `u` and `w`, except in the same row.
  let T : Set (Σ r, L r) := {v, u, w}
  have hT : ∀ s ∈ T, ∀ t ∈ T, s.1 ≠ t.1 → G.Adj s t := by
    rintro s (rfl | rfl | rfl) t (rfl | rfl | rfl) hst
    all_goals first | exact absurd rfl hst | assumption | exact G.symm.symm _ _ ‹_›
  have third : ∀ r r' : R, ∃ t ∈ T, t.1 ≠ r ∧ t.1 ≠ r' := by
    intro r r'
    by_contra! hno
    have h1 := hno v (by simp [T])
    have h2 := hno u (by simp [T])
    have h3 := hno w (by simp [T])
    by_cases hv' : v.1 = r
    · have h4 := h2 (hv' ▸ hu)
      have h5 := h3 (hv' ▸ hw)
      exact huw (h4.trans h5.symm)
    · have h4 := h1 hv'
      by_cases hu' : u.1 = r
      · exact hw ((h3 fun e ↦ huw (hu'.trans e.symm)).trans h4.symm)
      · exact hu ((h2 hu').trans h4.symm)
  refine Or.inr ⟨{x | ∀ t ∈ T, t.1 ≠ x.1 → G.Adj x t}, ?_, ?_, ?_⟩
  · exact fun t ht hne ↦ hT v (by simp [T]) t ht hne.symm
  · intro x hx y hy hxy
    obtain ⟨t, ht, h1, h2⟩ := third x.1 y.1
    exact h t x y (hx t ht h1).symm (hy t ht h2).symm h1.symm h2.symm hxy
  · intro x hx y hyx hadj
    have far : ∀ t ∈ T, t.1 ≠ y.1 → t.1 ≠ x.1 → G.Adj y t := fun t ht h1 h2 ↦
      h x y t hadj (hx t ht h2) hyx h2 h1.symm
    intro t ht hty
    by_cases htx : t.1 = x.1
    · obtain ⟨s, hs, h1, h2⟩ := third x.1 y.1
      have hst : s.1 ≠ t.1 := htx ▸ h1
      exact h s y t (far s hs h2 h1).symm (hT s hs t ht hst) h2.symm hst.symm hty.symm
    · exact far t ht hty htx

variable [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

theorem blocks_sum (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) := by
  have := Fintype.ofFinite (crossGraph G).ConnectedComponent
  simp only [count_eq_count, div_div_eq_mul_div, mul_div_assoc]
  exact (isBlocks_blockOf blocks).sum_sub_nonneg hG.nonneg hz hG.rows hG.load _

theorem blocks_row [Nonempty R] (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  goodRow_of_pathIneq hG hz (blocks_sum G m hG blocks z hz)

theorem blocks_prod (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ := by
  have := Fintype.ofFinite (crossGraph G).ConnectedComponent
  rw [count_eq_count]
  exact FreeLabel.prod_root_le_count_of_sum hG.nonneg (fun A w hw ↦
    (isBlocks_blockOf blocks).sum_sub_nonneg hG.nonneg hw hG.rows hG.load A) hz

#print axioms oneRowOrBlock_of_partners
#print axioms blocks_sum
#print axioms blocks_row
#print axioms blocks_prod
