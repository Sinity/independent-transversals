module

public import ClearRows.RingBlocks.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rows with few added conflicts

The results of `ClearRows.RingBlocks.Main` for halves that are given as sets of labels.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] [DecidableEq V]

/-- The labels `u` of row `i` and `v` of row `k` are in the halves `B j` and `A (j + 1)` for some
`j`. -/
def RingPair (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) : Prop :=
  (k = i + 1 ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = k + 1 ∧ v ∉ A k ∧ u ∈ A i)

instance (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) : Decidable (RingPair A i k u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Rows in halves `A i` and their complements, with few conflicts outside the ring. -/
structure System (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod n → V → ℝ)
    (A : ZMod n → Finset V) : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_one : ∀ i, ∑ u, P i u = 1
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  load : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2
  added : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v ∧ ¬ RingPair A i k u v then P k v else 0) ≤ 1 / 1000

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod n → V → ℝ} {A : ZMod n → Finset V}

lemma System.close (hn : 3 ≤ n) (h : System G P A) : Close G (fun i u ↦ decide (u ∈ A i)) P := by
  refine ⟨⟨h.nonneg, fun i ↦ ?_, fun i ↦ ?_⟩, hn, fun i u hu ↦ ?_⟩
  · simpa [sum_ite_mem] using h.half i
  · have e1 := sum_add_sum_compl (A i) (P i)
    rw [h.half, h.sum_one] at e1
    have e2 : ∑ u, (if decide (u ∈ A i) = true then 0 else P i u) = ∑ u ∈ (A i)ᶜ, P i u := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ A i)]
      simp [sum_ite, compl_eq_univ_sdiff, filter_notMem_eq_sdiff]
    rw [e2]
    linarith
  · have h1 := h.added i u hu
    have h2 (k : ZMod n) (hk : k ∈ univ.erase i) (v : V) :
        (P k v * if NearRing.Added G (fun i u ↦ decide (u ∈ A i)) i k u v then 1 else 0) =
          if G.Adj u v ∧ ¬ RingPair A i k u v then P k v else 0 := by
      have hne := ne_of_mem_erase hk
      have h3 : NearRing.Added G (fun i u ↦ decide (u ∈ A i)) i k u v ↔
          G.Adj u v ∧ ¬ RingPair A i k u v := by
        refine and_congr_right fun _ ↦ not_congr ?_
        by_cases hu : u ∈ A i <;> by_cases hv : v ∈ A k <;>
          simp [NearRing.place, RingPair, hu, hv, hne.symm, eq_sub_iff_add_eq, eq_comm]
      simp only [h3, mul_ite, mul_one, mul_zero]
    simp only [near, ← mul_sum]
    rw [sum_congr rfl fun k hk ↦ sum_congr rfl fun v _ ↦ h2 k hk v]
    linarith

omit [NeZero n] in
lemma cut_eq (i : ZMod n) : cut G (fun i u ↦ decide (u ∈ A i)) P i = min (1 / 500)
    (4 * ∑ u ∈ (A i)ᶜ, ∑ v ∈ A (i + 1), if G.Adj u v then 0 else P i u * P (i + 1) v) := by
  rw [cut, miss]
  congr 2
  rw [← sum_subset (subset_univ (A i)ᶜ) fun u _ hu ↦ by
    simp [NearRing.lack, show u ∈ A i by simpa using hu]]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu : u ∉ A i := by simpa using hu
  rw [← sum_subset (subset_univ (A (i + 1))) fun v _ hv ↦ by simp [NearRing.lack, hv]]
  exact sum_congr rfl fun v hv ↦ by by_cases hA : G.Adj u v <;> simp [NearRing.lack, hu, hv, hA]

/-- **Theorem 11.3**, with the measure of the missing conflicts. -/
theorem System.add_div_le (hn : 3 ≤ n) (h : System G P A) :
    (2 + (∑ i, min (1 / 500) (4 * ∑ u ∈ (A i)ᶜ, ∑ v ∈ A (i + 1),
      if G.Adj u v then 0 else P i u * P (i + 1) v)) / 3) / 2 ^ n ≤ free G P := by
  have h1 := two_add_le (h.close hn) h.load
  simp only [cut_eq] at h1
  rwa [div_le_iff₀ (by positivity), mul_comm (free G P)]

theorem System.two_div_le (hn : 3 ≤ n) (h : System G P A) : 2 / 2 ^ n ≤ free G P := by
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans (h.add_div_le hn)
  have h2 := sum_nonneg fun p (_ : p ∈ univ) ↦ cut_nonneg (G := G) (h.close hn).toRows p
  simp only [cut_eq] at h2
  linarith

/-- The case of equality in Theorem 11.3. -/
theorem System.adj_iff (hn : 3 ≤ n) (h : System G P A) (heq : free G P = 2 / 2 ^ n)
    {i k : ZMod n} (hik : i ≠ k) {u v : V} (hu : P i u ≠ 0) (hv : P k v ≠ 0) :
    G.Adj u v ↔ RingPair A i k u v := by
  have h1 : 2 ^ n * free G P = 2 := by rw [heq, mul_div_cancel₀ _ (by positivity)]
  simpa [RingPair] using adj_iff_of_eq (h.close hn) h.load h1 hik hu hv

end ClearRows.RingBlocks
