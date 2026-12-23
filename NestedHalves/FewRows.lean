module

public import FewRows.Data.Rows4
public import FewRows.Data.Rows5
public import FewRows.Data.Rows6
public import FewRows.Data.Rows7
public import NestedHalves.Shift
public import RingLinks

@[expose] public section

/-!
# The bound for at most seven rows

For at most three rows, every row is linked to at most two others, and `RingLinks` applies. For
four to seven rows, `FewRows` has certificates.
-/

open Finset
namespace NestedHalves

theorem rowBound_of_le_three {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) : RowBound k := by
  classical
  intro L _ w h0 h1 G hG
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := RingLinks.weighted_version G (fun i a => w ⟨i, a⟩) (fun _ _ => h0 _) h1 (fun i => ?_)
    fun i => ?_
  · rw [Fintype.card_fin] at h
    refine h.trans_eq ?_
    rw [sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
    congr!
  · have h2 : {s | s ≠ i ∧ ∃ a b, G.Adj ⟨i, a⟩ ⟨s, b⟩} ⊆ (univ.erase i : Finset (Fin k)) :=
      fun s hs => mem_coe.mpr (mem_erase.mpr ⟨hs.1, mem_univ s⟩)
    have h3 := Set.ncard_le_ncard h2 (finite_toSet _)
    rw [Set.ncard_coe_finset, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h3
    omega
  · have e : ∀ a, ∑ s ∈ univ.erase i, ∑ b, w ⟨i, a⟩ * w ⟨s, b⟩ *
        (if G.Adj ⟨i, a⟩ ⟨s, b⟩ then 1 else 0) ≤ w ⟨i, a⟩ * (1 / 2) := by
      intro a
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hG ⟨i, a⟩) (h0 _))
      rw [sum_filter, Fintype.sum_sigma, ← add_sum_erase univ _ (mem_univ i)]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, sum_const_zero, zero_add, mul_sum]
      refine sum_congr rfl fun s hs => sum_congr rfl fun b _ => ?_
      simp only [ne_of_mem_erase hs, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero]
    calc _ = ∑ a, ∑ s ∈ univ.erase i, ∑ b, w ⟨i, a⟩ * w ⟨s, b⟩ *
            (if G.Adj ⟨i, a⟩ ⟨s, b⟩ then 1 else 0) := by
          rw [sum_comm]
          congr!
      _ ≤ ∑ a, w ⟨i, a⟩ * (1 / 2) := sum_le_sum fun a _ => e a
      _ = 1 / 2 := by rw [← sum_mul, h1, one_mul]

theorem rowBound_of_le_seven {k : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) : RowBound k := by
  rcases Nat.lt_or_ge 3 k with h | h
  · obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    · exact fun _ _ w h0 h1 G hG =>
        FewRows.two_div_le_of_proves FewRows.rows4_proves w h0 h1 G hG
    · exact fun _ _ w h0 h1 G hG =>
        FewRows.two_div_le_of_proves FewRows.rows5_proves w h0 h1 G hG
    · exact fun _ _ w h0 h1 G hG =>
        FewRows.two_div_le_of_proves FewRows.rows6_proves w h0 h1 G hG
    · exact fun _ _ _ h0 h1 G hG => FewRows.rows7_two_div_le h0 h1 G hG
  · exact rowBound_of_le_three hk h

end NestedHalves
