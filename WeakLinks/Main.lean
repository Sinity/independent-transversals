module

public import WeakLinks.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import WeakLinks.Component
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# Small groups of rows with weak links between them

If the components of the heavy links have at most `k` rows, and each can be merged along dense links
and then along a forest, then `WeakBound` gives at least `2 d ^ n` independent transversals for
`n > k` rows. The blocks are the components of the heavy links.
-/

public section

namespace WeakLinks

open Finset Real

/-- A lower bound for `log 2`, from `log x ≥ 1 - 1 / x` for a number `x` with `x ^ 20 ≤ 2`. -/
private theorem le_log_two : 27 / 40 ≤ log 2 := by
  have h1 : 1 - (800 / 773 : ℝ)⁻¹ ≤ log (800 / 773) :=
    one_sub_inv_le_log_of_pos (by norm_num)
  have h2 : log ((800 / 773 : ℝ) ^ 20) ≤ log 2 := log_le_log (by positivity) (by norm_num)
  rw [log_pow] at h2
  norm_num at h1 h2
  linarith

/-- **Small groups of rows with weak links between them**, with `WeakBound` as a premise. Here `D`
is a graph of dense links, and the heavy links between different components of `D` run along the
edges of a forest `T`. -/
theorem two_mul_pow_le_count (weak : WeakBound) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R : Type) [Fintype R] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d))),
      (∀ v, degree G v ≤ d) → k < Fintype.card R →
      (∀ r, {s | (heavy G (δ * d)).Reachable r s}.ncard ≤ k) →
      ∀ D : SimpleGraph R, D ≤ dense G → ∀ T : SimpleGraph D.ConnectedComponent, T.IsAcyclic →
      (∀ r s, (heavy G (δ * d)).Adj r s → D.connectedComponentMk r ≠ D.connectedComponentMk s →
        T.Adj (D.connectedComponentMk r) (D.connectedComponentMk s)) →
      2 * d ^ Fintype.card R ≤ count G := by
  classical
  obtain ⟨δ, hδ, h⟩ := weak k (4 ^ k) (1 / (100 * (k + 1))) (by positivity)
  refine ⟨min δ (1 / 3), by positivity, fun R _ d G hdeg hcard hcomp D hD T hT hlinks ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow (by lia), mul_zero]
    exact Nat.zero_le _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set H := heavy G (min δ (1 / 3) * d) with hHdef
  have hDH : D ≤ H := hD.trans (dense_le_heavy hd ((min_le_right _ _).trans_lt (by norm_num)))
  let b : R → H.ConnectedComponent := H.connectedComponentMk
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hH : ∀ r s, H.Adj r s → b r = b s := fun r s hrs ↦
    SimpleGraph.ConnectedComponent.sound hrs.reachable
  have hlight : ∀ r s, r ≠ s → ¬ H.Adj r s → Light G (δ * d) r s := by
    intro r s hne hrs
    have hl : Light G (min δ (1 / 3) * d) r s := by
      by_contra hl
      exact hrs ⟨hne, hl⟩
    exact hl.mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hd'.le)
  have hsurj : ∀ β, Nonempty {r // b r = β} := fun β ↦
    β.ind fun r ↦ ⟨⟨r, rfl⟩⟩
  have hsize : ∀ β, Fintype.card {r // b r = β} ≤ k := by
    intro β
    obtain ⟨r, rfl⟩ := hsurj β
    refine le_of_eq_of_le ?_ (hcomp r)
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun s ↦
      SimpleGraph.ConnectedComponent.eq.trans SimpleGraph.reachable_comm)).trans
        (Nat.card_coe_set_eq {s | H.Reachable r s})
  choose ν hν hent using fun β ↦ exists_blockLaw hd hdeg hH hD hDH hT hlinks
    (fun r s hne hrs _ ↦ hlight r s hne hrs) β
  have key := h R H.ConnectedComponent d G b ν hd hdeg hsize
    (fun r s hrs ↦ hlight r s (fun e ↦ hrs (congrArg b e)) fun hadj ↦ hrs (hH r s hadj))
    fun β ↦ { hν β with
      density := fun x ↦ ((hν β).density x).trans
        (pow_le_pow_right₀ (by norm_num) (hsize β)) }
  -- Add the entropies of the blocks.
  set n := Fintype.card R
  set m := Fintype.card H.ConnectedComponent
  have hn : ∑ β, (Fintype.card {r // b r = β} : ℝ) = n := by
    have h := Fintype.sum_fiberwise b fun _ ↦ (1 : ℝ)
    simpa [n] using h
  have hsum := sum_le_sum fun β (_ : β ∈ univ) ↦ hent β
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hn, ← mul_sum,
    Fintype.sum_fiberwise b fun r ↦ ∑ v, 1 / (2 * (d : ℝ)) * (outside G b (r, v) / d : ℝ),
    sum_const, card_univ, nsmul_eq_mul] at hsum
  have hnk : (n : ℝ) ≤ m * k := by
    rw [← hn]
    refine (sum_le_card_nsmul univ _ (k : ℝ) fun β _ ↦ by exact_mod_cast hsize β).trans ?_
    rw [card_univ, nsmul_eq_mul]
  have hm : (2 : ℝ) ≤ m := by
    have h1 : k < m * k := by exact_mod_cast (Nat.cast_lt.mpr hcard).trans_le hnk
    have h2 : 1 < m := by
      by_contra! h2
      exact absurd h1 (not_lt.mpr ((Nat.mul_le_mul_right k h2).trans (one_mul k).le))
    exact_mod_cast h2
  have herr : 1 / (100 * ((k : ℝ) + 1)) * n ≤ m / 100 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hgain : log 2 ≤ m * (2 * log 2 - 1) - m / 100 := by nlinarith [le_log_two]
  have hfinal : ((2 * d ^ n : ℕ) : ℝ) ≤ count G := by
    refine le_trans ?_ key
    push_cast
    rw [← exp_log (show (0 : ℝ) < 2 * d ^ n by positivity), exp_le_exp,
      log_mul two_ne_zero (by positivity), log_pow]
    linarith
  exact_mod_cast hfinal

end WeakLinks
