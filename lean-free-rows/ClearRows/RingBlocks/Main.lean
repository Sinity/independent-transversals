module

public import ClearRows.RingBlocks.Blocks
public import ClearRows.RingBlocks.Mass
import Mathlib.Tactic.Linarith

/-!
# Rows near the ring

* `two_add_le`: the lower bound for the probability that there is no conflict.
* `adj_iff_of_eq`: equality holds only for the ring.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset NearRing

/-- The probability that there is no conflict. -/
noncomputable def free {n : ℕ} [NeZero n] {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : ZMod n → V → ℝ) : ℝ :=
  mean P (noConflict G)

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- **The lower bound.** -/
theorem two_add_le (h : Close G a P) (load : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2) :
    2 + (∑ p, cut G a P p) / 3 ≤ 2 ^ n * free G P := by
  have c0 (p : ZMod n) : 0 ≤ cut G a P p := cut_nonneg h.toRows p
  obtain ⟨t, S, hS, hc⟩ : ∃ (t : ZMod n) (S : Finset (ZMod n × Bool)),
      (S = ∅ ∨ S = setB (block t) ∧ ∀ i, 4 ≤ #(rows (block t) (block t i))) ∧
        2 * ∑ p, cut G a P p ≤
          ∑ s ∈ setA (block t), cut G a P s.1 + ∑ s ∈ S, cut G a P s.1 := by
    rcases h.three.eq_or_lt with h3 | h4
    · exact ⟨0, ∅, .inl rfl, by rw [sum_three h3.symm, sum_empty, add_zero]⟩
    · obtain ⟨t, ht⟩ := exists_start h4 c0
      exact ⟨t, _, .inr ⟨rfl, le_size h4 t⟩, ht⟩
  have LB : Layout (block t) wordB S := by
    rcases hS with rfl | ⟨rfl, -⟩
    · exact ⟨by simp, by simp, by simp, size_le t⟩
    · exact layoutB h.three (size_le t)
  have h1 := le_mean (b := true) h (layoutA h.three (size_le t))
  have h2 := le_mean (b := false) h LB
  have h3 := sum_total_le (G := G) h.toRows h.three (size_le t) hS
  have h4 := sum_plain_le_cut h load
  have h5 := sum_nonneg fun p (_ : p ∈ univ) ↦ c0 p
  rw [free]
  linarith

/-- **The case of equality.** -/
theorem adj_iff_of_eq (h : Close G a P) (load : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2)
    (heq : 2 ^ n * free G P = 2) {i k : ZMod n} (hik : i ≠ k) {u v : V} (hu : P i u ≠ 0)
    (hv : P k v ≠ 0) : G.Adj u v ↔ (k = i + 1 ∧ a i u = false ∧ a k v = true) ∨
      (i = k + 1 ∧ a k v = false ∧ a i u = true) := by
  have h1 := two_add_le h load
  have c0 (p : ZMod n) : 0 ≤ cut G a P p := cut_nonneg h.toRows p
  have h2 : ∑ p, cut G a P p = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun p _ ↦ c0 p)
  have h3 (p : ZMod n) : miss G a P p = 0 := by
    have h4 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ c0 p).mp h2 p (mem_univ p)
    rw [cut] at h4
    rcases min_choice (1 / 500) (miss G a P p) with h5 | h5 <;> rw [h5] at h4
    · norm_num at h4
    · exact h4
  have h6 : missing G a P = 0 := sum_eq_zero fun p _ ↦ by
    have := h3 p
    rw [miss] at this
    linarith
  exact adj_iff h.toRows h6 ((mass_le h.toRows (by have := h.three; omega) load).trans h6.le)
    hik hu hv

end ClearRows.RingBlocks
