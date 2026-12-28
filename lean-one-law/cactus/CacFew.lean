import CacMin
import CacCount

/-!
# Theorem 6.1, part 4: systems with few independent cycles
-/

namespace Cactus
open Finset
open scoped Classical
noncomputable section

/-- a minimal system whose row graph has at most `μ` independent cycles has at most `20 (μ - 1)`
rows -/
theorem minimal_rows {n : ℕ} {μ : ℕ} {G : SimpleGraph (Fin n × Fin (2 * 2))}
    (h : MinimalIn (fun x => x ≤ (μ : ℤ)) G) : n ≤ 20 * (μ - 1) := by
  set T := Thick.rowsOf G with hT
  have hc : T.Connected := h.connected
  have h2 : ∀ v, 2 ≤ T.degree v := fun v => by
    obtain ⟨j, j', hne, h1, h3⟩ := h.two_neighbors v
    have : ({j, j'} : Finset (Fin n)) ⊆ T.neighborFinset v := by
      intro x hx
      rw [T.mem_neighborFinset]
      rcases mem_insert.1 hx with rfl | hx
      · exact h1
      · rw [mem_singleton.1 hx]; exact h3
    have := card_le_card this
    rwa [card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at this
  by_cases ex : ∃ x, 3 ≤ T.degree x
  · obtain ⟨x, hx⟩ := ex
    have c := count hc h2 hx fun r inj S => h.no_seven r inj S
    rw [Fintype.card_fin, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at c
    have b := h.mem
    unfold beta at b
    have c1 : Nat.card T.ConnectedComponent = 1 := by
      have := hc.preconnected.subsingleton_connectedComponent
      obtain ⟨v⟩ := hc.nonempty
      exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨T.connectedComponentMk v⟩⟩
    rw [← hT, c1, Nat.card_eq_fintype_card, Fintype.card_fin] at b
    omega
  · push Not at ex
    exact absurd (cactus_strong G h.rows h.deg
      (cactus_of_two T hc fun v => le_antisymm (Nat.lt_succ_iff.1 (ex v)) (h2 v))) h.none

/-- **Theorem 6.1, part 4.** If all systems of degree at most two with at most `μ`
independent cycles and at most `20 (μ - 1)` rows have strong laws, then so have all systems of degree
at most two with at most `μ` independent cycles. -/
theorem few_rows (μ : ℕ)
    (small : ∀ n ≤ 20 * (μ - 1), ∀ G : SimpleGraph (Fin n × Fin (2 * 2)),
      (∀ i a b, ¬ G.Adj (i, a) (i, b)) → (∀ v, (G.neighborSet v).ncard ≤ 2) →
      beta (Thick.rowsOf G) ≤ μ → ∃ P, Strong G P)
    {I : Type*} [Fintype I] (G : SimpleGraph (I × Fin (2 * 2)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (cycles : beta (Thick.rowsOf G) ≤ μ) : ∃ P, Strong G P := by
  -- systems on `Fin n`
  have fin : ∀ (n : ℕ) (G : SimpleGraph (Fin n × Fin (2 * 2))),
      (∀ i a b, ¬ G.Adj (i, a) (i, b)) → (∀ v, (G.neighborSet v).ncard ≤ 2) →
      beta (Thick.rowsOf G) ≤ μ → ∃ P, Strong G P := by
    intro n G h1 h2 h3
    by_contra h4
    obtain ⟨m, G', h⟩ := exists_minimalIn (q := fun x => x ≤ (μ : ℤ)) (fun x y h h' => h.trans h')
      h3 h1 h2 h4
    exact h.none (small m (minimal_rows h) G' h.rows h.deg h.mem)
  set e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm with he
  have S := sys_of rows deg
  have E : En e (univ : Finset I) := ⟨e.injective, fun _ => mem_univ _, fun i _ => e.surjective i⟩
  have S' : Sys (G.comap fun v : Fin (Fintype.card I) × L => (e v.1, v.2)) :=
    ⟨fun i a b h => S.rows _ a b h, fun i a => by
      have := dg_comap (G : SimpleGraph (I × L)) E i a
      unfold dg at this
      rw [this]
      exact S.le univ _ a⟩
  have hb : beta (Thick.rowsOf (d := 2) (G.comap fun v : Fin (Fintype.card I) × L => (e v.1, v.2)))
      ≤ beta (Thick.rowsOf G) :=
    beta_le e e.injective fun x y h => ⟨e.injective.ne h.1, h.2⟩
  have h := (strong_iff _).1 (fin _ _ S'.rows S'.ncard (hb.trans cycles))
  refine (strong_iff G).2 ((SL.of_comap E ?_).move E
    ⟨Function.injective_id, fun _ => mem_univ _, fun i _ => ⟨i, rfl⟩⟩)
  convert h

end
end Cactus

#print axioms Cactus.few_rows
