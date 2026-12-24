module

public import FactorTwo.Hub
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Forests of rows

The rows with conflicts between them are the edges of a forest, and every label has conflicts of
mean at most `1 / 2` with every single other row. The labels have positive weights. A row at the end
of the forest is removed, and its weights go into the weights of its only neighbour (`log_link`).
-/

@[expose] public section

namespace FactorTwo

open Finset Function

/-- In a forest every nonempty set of vertices has a vertex with at most one neighbour in it. -/
theorem exists_leaf {R : Type*} {H : SimpleGraph R} (hH : H.IsAcyclic) {A : Finset R}
    (hA : A.Nonempty) : ∃ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, H.Adj i j → H.Adj i k → j = k := by
  classical
  by_contra! h
  have _ : Nonempty A := hA.to_subtype
  let K := H.induce (A : Set R)
  have h1 : K.edgeSet.ncard + 1 ≤ Nat.card A := (hH.induce _).ncard_edgeSet_add_one_le_card
  have h2 (i : A) : 2 ≤ K.degree i := by
    obtain ⟨j, hj, k, hk, hij, hik, hjk⟩ := h i i.2
    rw [← K.card_neighborFinset_eq_degree, ← card_pair (a := (⟨j, hj⟩ : A)) (b := ⟨k, hk⟩)
      (by simpa using hjk)]
    refine card_le_card fun l hl ↦ ?_
    rcases mem_insert.mp hl with rfl | hl
    · simpa [K] using hij
    · rw [mem_singleton.mp hl]
      simpa [K] using hik
  have h3 := K.sum_degrees_eq_twice_card_edges
  have h4 : 2 * Fintype.card A ≤ ∑ i, K.degree i := by
    simpa [mul_comm] using sum_le_sum fun i (_ : i ∈ univ) ↦ h2 i
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card] at h1
  lia

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ i, Fintype (L i)]
  {p : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ}

theorem log_forest (hs : IsSystem p c) {H : SimpleGraph R} (hH : H.IsAcyclic)
    (link : ∀ i j, ¬ H.Adj i j → ∀ a b, c i j a b = 0)
    (load_le : ∀ i j a, load p c i a j ≤ 1 / 2) (n : ℕ) :
    ∀ A : Finset R, #A = n + 1 → ∀ w : ∀ i, L i → ℝ, (∀ i a, 0 < w i a) →
      0 < mean p (fun x ↦ (∏ i ∈ A, w i (x i)) * avoid c A x) ∧
      ∑ i ∈ A, ∑ a, p i a * Real.log (w i a) - n * Real.log 2 ≤
        Real.log (mean p fun x ↦ (∏ i ∈ A, w i (x i)) * avoid c A x) := by
  induction n with
  | zero =>
    intro A hA w hw
    obtain ⟨i, rfl⟩ := card_eq_one.mp hA
    simp only [prod_singleton, avoid_singleton, mul_one, sum_singleton, Nat.cast_zero, zero_mul,
      sub_zero, mean_one_row hs.sum_one i (w i)]
    exact ⟨sum_mul_pos (hs.nonneg i) (hs.sum_one i) (hw i),
      sum_mul_log_le (hs.nonneg i) (hs.sum_one i) (hw i)⟩
  | succ n ih =>
    intro A hA w hw
    obtain ⟨i, hi, hleaf⟩ := exists_leaf hH (card_pos.mp (by lia : 0 < #A))
    have hB : #(A.erase i) = n + 1 := by rw [card_erase_of_mem hi, hA, Nat.add_sub_cancel]
    -- The row `i` has conflicts with no row of `A` except perhaps `j`.
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ A.erase i, ∀ k ∈ A.erase i, k ≠ j → ¬ H.Adj i k := by
      by_cases h : ∃ j ∈ A.erase i, H.Adj i j
      · obtain ⟨j, hj, hij⟩ := h
        exact ⟨j, hj, fun k hk hkj hik ↦
          hkj (hleaf k (mem_of_mem_erase hk) j (mem_of_mem_erase hj) hik hij)⟩
      · push Not at h
        obtain ⟨j, hj⟩ := card_pos.mp (by lia : 0 < #(A.erase i))
        exact ⟨j, hj, fun k hk _ ↦ h k hk⟩
    have hji := ne_of_mem_erase hj
    let S (b : L j) : ℝ := ∑ a, p i a * ((1 - c j i b a) * w i a)
    have hS (b) : 0 < S b := link_pos (c := c j i) (hs.nonneg i) (hs.sum_one i) (hs.le_one j i)
      (load_le j i) (hw i) b
    let w' : ∀ i, L i → ℝ := update w j fun b ↦ S b * w j b
    have hw' (k a) : 0 < w' k a := by
      rcases eq_or_ne k j with rfl | hk
      · simpa [w'] using mul_pos (hS a) (hw k a)
      · simpa [w', update_of_ne hk] using hw k a
    have hmean : mean p (fun x ↦ (∏ i ∈ A, w i (x i)) * avoid c A x) =
        mean p fun x ↦ (∏ k ∈ A.erase i, w' k (x k)) * avoid c (A.erase i) x := by
      rw [mean_resample hs.sum_one i]
      congr 1
      ext x
      have h1 (a : L i) : (∏ k ∈ A, w k (update x i a k)) * avoid c A (update x i a) =
          (1 - c j i (x j) a) * w i a *
            ((∏ k ∈ A.erase i, w k (x k)) * avoid c (A.erase i) x) := by
        have h2 := avoid_insert (c := c) hs.symm (notMem_erase i A) (update x i a)
        have h3 : ∏ k ∈ A.erase i, (1 - c i k (update x i a i) (update x i a k)) =
            1 - c j i (x j) a := by
          rw [prod_eq_single_of_mem j hj fun k hk hkj ↦ by rw [link i k (hj' k hk hkj), sub_zero],
            update_self, update_of_ne hji, hs.symm i j]
        have h4 : ∏ k ∈ A.erase i, w k (update x i a k) = ∏ k ∈ A.erase i, w k (x k) :=
          prod_congr rfl fun k hk ↦ by rw [update_of_ne (ne_of_mem_erase hk)]
        rw [insert_erase hi, h3,
          avoid_congr (update x i a) x fun k hk ↦ update_of_ne (ne_of_mem_erase hk) _ _] at h2
        rw [h2, ← mul_prod_erase A _ hi, update_self, h4]
        ring
      have h2 : ∏ k ∈ A.erase i, w' k (x k) = S (x j) * ∏ k ∈ A.erase i, w k (x k) := by
        rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ (fun k ↦ w k (x k)) hj,
          prod_congr rfl fun k hk ↦ by
            rw [show w' k = w k from update_of_ne (ne_of_mem_erase hk) _ _]]
        simp only [w', update_self, mul_assoc]
      simp only [h1]
      rw [h2, mul_assoc, sum_mul]
      exact sum_congr rfl fun a _ ↦ by ring
    have h3 := ih _ hB w' hw'
    rw [hmean]
    refine ⟨h3.1, le_trans ?_ h3.2⟩
    have h4 := log_link (c := c j i) (hs.nonneg j) (hs.nonneg i) (hs.sum_one j) (hs.sum_one i)
      (hs.zero_le j i) (hs.le_one j i) (load_le j i)
      (fun a ↦ by simpa only [load, hs.symm i j] using load_le i j a) (hw i)
    have h5 : ∑ a, p j a * Real.log (w' j a) =
        ∑ b, p j b * Real.log (S b) + ∑ b, p j b * Real.log (w j b) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [show w' j b = S b * w j b by simp [w'], Real.log_mul (hS b).ne' (hw j b).ne', mul_add]
    have h6 : ∑ k ∈ (A.erase i).erase j, ∑ a, p k a * Real.log (w' k a) =
        ∑ k ∈ (A.erase i).erase j, ∑ a, p k a * Real.log (w k a) :=
      sum_congr rfl fun k hk ↦ by
        rw [show w' k = w k from update_of_ne (ne_of_mem_erase hk) _ _]
    rw [← add_sum_erase A _ hi, ← add_sum_erase _ _ hj, ← add_sum_erase (A.erase i) (fun k ↦
      ∑ a, p k a * Real.log (w' k a)) hj, h5, h6]
    change _ ≤ ∑ b, p j b * Real.log (S b) at h4
    push_cast
    linarith

end FactorTwo
