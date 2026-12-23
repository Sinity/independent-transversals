module

public import WeakLinks.Basic
import DenseLinks.TwoRows
import WeakLinks.Blocks
import WeakLinks.Component
import WeakLinks.Main
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Small groups of rows with weak links between them

The rows form a finite type `R`, every row has the labels `Fin (2 * d)`, and `G` is a graph on the
pairs of a row and a label. The bound for blocks of rows with light links between them,
`blocks_with_weak_links`, gives the sharp count for small groups of rows.
-/

namespace WeakLinks

open Finset Real

open scoped Classical in
/-- **A density on two related probability spaces.** If every element of either space is related to
mass at least `1 / 2` of the other, and the unrelated pairs have mass `α`, then some density `f ≤ 4`
on the relation has the right marginals, information at most `log 2`, and information at most
`2 * log 2 - 1 + 4 * (1 - log 2) * α`. -/
theorem bounded_density {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (S : I → J → Prop) (rows : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (columns : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧ (∀ i j, f i j ≤ 4) ∧
      ∑ i, ∑ j, μ i * ν j * f i j * log (f i j) ≤ log 2 ∧
      ∑ i, ∑ j, μ i * ν j * f i j * log (f i j) ≤
        2 * log 2 - 1 + 4 * (1 - log 2) * ∑ i, ∑ j, μ i * ν j * (if S i j then 0 else 1) := by
  obtain ⟨f, h0, hS, hrow, hcol, h4, h2, hα⟩ :=
    DenseLinks.exists_density μ ν hμ hν hμ1 hν1 S rows columns
  have h := DenseLinks.sum_mul_log_le hμ hν hμ1 h0 hrow le_rfl
  exact ⟨f, h0, hS, hrow, hcol, h4, h.trans (by linarith), h.trans (DenseLinks.half_add_le h2 hα)⟩

open scoped Classical in
/-- **Blocks of rows with weak links between them.** Row `r` lies in the block `b r`. The law `ν β`
chooses one label from each row of the block `β`. Every label has probability `1 / (2 d)`, and the
density with respect to independent uniform choices is at most `F`. Two adjacent labels may be
chosen together only if every label of either row has at most `δ d` neighbours in the other row; the
same holds for the rows of different blocks. The number of independent transversals is then at least
the exponential of the sum of the entropies, minus `1 - log 2` times the sum over the rows of the
average of `θ`, minus `ε` for each row. Here `θ d` is the number of neighbours of a label outside
its block. -/
theorem blocks_with_weak_links (k : ℕ) (F ε : ℝ) (_ : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R B : Type) [Fintype R] [Fintype B] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
      (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ), 0 < d →
      (∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) →
      (∀ β, Fintype.card {r // b r = β} ≤ k) →
      (∀ r s, b r ≠ b s → ∀ v, ({w | G.Adj (r, v) (s, w)}.ncard : ℝ) ≤ δ * d) →
      (∀ β x, 0 ≤ ν β x) → (∀ β, ∑ x, ν β x = 1) →
      (∀ β r v, ∑ x, (if x r = v then ν β x else 0) = 1 / (2 * d)) →
      (∀ β x, (2 * d) ^ Fintype.card {r // b r = β} * ν β x ≤ F) →
      (∀ β x, ν β x ≠ 0 → ∀ r s : {r // b r = β}, r ≠ s → G.Adj (r, x r) (s, x s) →
        (∀ v, ({w | G.Adj (r, v) (s, w)}.ncard : ℝ) ≤ δ * d) ∧
        ∀ w, ({v | G.Adj (s, w) (r, v)}.ncard : ℝ) ≤ δ * d) →
      exp (∑ β, ∑ x, negMulLog (ν β x)
        - (1 - log 2) * ∑ r, ∑ v : Fin (2 * d),
            1 / (2 * d) * ({u | b u.1 ≠ b r ∧ G.Adj (r, v) u}.ncard / d : ℝ)
        - ε * Fintype.card R) ≤
        {x : R → Fin (2 * d) | ∀ r s, r ≠ s → ¬ G.Adj (r, x r) (s, x s)}.ncard := by
  obtain ⟨δ, hδ, h⟩ := weakBound k F ε ‹0 < ε›
  exact ⟨δ, hδ, fun R B _ _ d G b ν hd hdeg hk hlight h0 h1 hmarg hdens hconf ↦
    h R B d G b ν hd hdeg hk (fun r s hrs ↦ ⟨hlight r s hrs, hlight s r hrs.symm⟩)
      fun β ↦ ⟨h0 β, h1 β, hmarg β, hdens β, hconf β⟩⟩

/-- **Small groups of rows with weak links between them.** For every `k` there is `δ > 0` such that
a graph with `n > k` rows of `2 * d` labels and maximum degree at most `d` has at least `2 * d ^ n`
independent transversals if the components of the graph `H` of the heavy links have at most `k`
rows, and the groups formed by the graph `D` of the dense links are joined by the other heavy links
as a forest. -/
theorem small_groups (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R : Type) [Fintype R] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d)))
      (_ : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (_ : k < Fintype.card R)
      (H D : SimpleGraph R)
      (_ : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ((∃ v, δ * d < {w | G.Adj (r, v) (s, w)}.ncard) ∨
        ∃ w, δ * d < {v | G.Adj (s, w) (r, v)}.ncard))
      (_ : ∀ r s, D.Adj r s ↔ r ≠ s ∧ d ≤ (⨅ v, {w | G.Adj (r, v) (s, w)}.ncard) +
        ⨅ w, {v | G.Adj (s, w) (r, v)}.ncard)
      (_ : ∀ c : H.ConnectedComponent, c.supp.ncard ≤ k)
      (_ : (SimpleGraph.fromRel fun c c' : D.ConnectedComponent ↦
        ∃ r s, D.connectedComponentMk r = c ∧ D.connectedComponentMk s = c' ∧
          H.Adj r s).IsAcyclic),
      2 * d ^ Fintype.card R ≤
        {x : R → Fin (2 * d) | ∀ r s, r ≠ s → ¬ G.Adj (r, x r) (s, x s)}.ncard := by
  obtain ⟨δ, hδ, h⟩ := two_mul_pow_le_count weakBound k
  refine ⟨δ, hδ, fun R _ d G hdeg hcard H D hH hD hcomp hT ↦ ?_⟩
  have hheavy : heavy G (δ * d) = H := by
    ext r s
    rw [hH]
    refine and_congr_right fun _ ↦ ?_
    simp only [Light, not_and_or, not_forall, not_le]
    rfl
  subst hheavy
  refine h R d G hdeg hcard (fun r ↦ ?_) D (fun r s hrs ↦ ?_) _ hT fun r s hrs hne ↦ ?_
  · refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun s ↦ ?_))
      (hcomp ((heavy G (δ * d)).connectedComponentMk r))
    exact SimpleGraph.reachable_comm.trans SimpleGraph.ConnectedComponent.eq.symm
  · obtain ⟨hne, hle⟩ := (hD r s).mp hrs
    exact ⟨hne, _, _, hle, fun v ↦ ciInf_le (OrderBot.bddBelow _) v,
      fun w ↦ ciInf_le (OrderBot.bddBelow _) w⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl ⟨r, s, rfl, rfl, hrs⟩⟩

end WeakLinks
