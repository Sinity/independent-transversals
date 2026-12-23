module

public import ClearSets.ManyClear.Target
import ClearSets.ManyClear.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rows with their own labels

Each row has a label type of its own. Conflicts between labels of the same row and conflicts of
labels of weight zero do not count.

* `choose_le`: the bound.
* `eq_iff`: equality holds exactly for the unions of rings with more than `m` rows each.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)]

/-- The laws of the rows on the common set of labels. -/
noncomputable def common (μ : ∀ i, V i → ℝ) (i : I) (p : Σ i, V i) : ℝ :=
  if p.1 = i then μ p.1 p.2 else 0

/-- The conflicts between labels of different rows that have positive weight. -/
def commonGraph (μ : ∀ i, V i → ℝ) (G : SimpleGraph (Σ i, V i)) : SimpleGraph (I × Σ i, V i) where
  Adj p q := (p.2.1 = p.1 ∧ 0 < μ p.2.1 p.2.2) ∧ (q.2.1 = q.1 ∧ 0 < μ q.2.1 q.2.2) ∧
    p.1 ≠ q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

variable {μ : ∀ i, V i → ℝ} {G : SimpleGraph (Σ i, V i)}

lemma sum_common (i : I) (f : (Σ i, V i) → ℝ) :
    ∑ p, (if p.1 = i then f p else 0) = ∑ v, f ⟨i, v⟩ := by
  rw [Fintype.sum_sigma, sum_eq_single_of_mem i (mem_univ i) fun k _ hk ↦
    sum_eq_zero fun v _ ↦ ite_eq_right hk]
  exact sum_congr rfl fun v _ ↦ ite_eq_left rfl

lemma system_common (h0 : ∀ i v, 0 ≤ μ i v) (h1 : ∀ i, ∑ v, μ i v = 1)
    (h2 : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    System (common μ) (commonGraph μ G) := by
  refine ⟨fun i p ↦ ?_, fun i ↦ ?_, fun p q hA ↦ hA.2.2.1, ?_⟩
  · rw [common]
    split_ifs
    exacts [h0 _ _, le_rfl]
  · simp only [common, sum_common i fun p ↦ μ p.1 p.2, h1]
  · rintro ⟨i, i', u⟩
    by_cases hp : i' = i ∧ 0 < μ i' u
    · obtain ⟨rfl, hu⟩ := hp
      refine le_trans ?_ (h2 i' u hu)
      rw [← sum_erase univ (a := i') (sum_eq_zero fun q _ ↦ ite_eq_right fun hA ↦ hA.2.2.1 rfl)]
      refine sum_le_sum fun k _ ↦ ?_
      rw [← sum_common k fun q ↦ if G.Adj ⟨i', u⟩ q then μ q.1 q.2 else 0]
      refine sum_le_sum fun q _ ↦ ?_
      by_cases hA : (commonGraph μ G).Adj (i', ⟨i', u⟩) (k, q)
      · rw [ite_eq_left hA, common, ite_eq_left hA.2.1.1, ite_eq_left hA.2.1.1,
          ite_eq_left hA.2.2.2]
      · rw [ite_eq_right hA]
        split_ifs
        exacts [h0 _ _, le_rfl, le_rfl]
    · refine (sum_eq_zero fun k _ ↦ sum_eq_zero fun q _ ↦ ite_eq_right fun hA ↦ hp hA.1).le.trans ?_
      norm_num

/-- The mean number of sets of `m` clear rows, as a sum of probabilities. -/
lemma moment_common (h0 : ∀ i v, 0 ≤ μ i v) (m : ℕ) :
    moment (common μ) (commonGraph μ G) univ m =
      ∑ S ∈ powersetCard m univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i) := by
  have e1 : moment (common μ) (commonGraph μ G) univ m = ∑ x : ∀ i, V i, (∏ i, μ i (x i)) *
      num (commonGraph μ G) univ m fun i ↦ ⟨i, x i⟩ := by
    symm
    refine Fintype.sum_of_injective (fun (x : ∀ i, V i) i ↦ (⟨i, x i⟩ : Σ i, V i))
      (fun x y hxy ↦ funext fun i ↦ eq_of_heq (Sigma.mk.inj (congrFun hxy i)).2) _ _
        (fun x hx ↦ ?_) fun x ↦ ?_
    · obtain ⟨i, hi⟩ : ∃ i, (x i).1 ≠ i := by
        by_contra h2
        push Not at h2
        refine hx ⟨fun i ↦ h2 i ▸ (x i).2, funext fun i ↦ ?_⟩
        exact Sigma.ext (h2 i).symm (by simp)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
    · exact congrArg (· * _) (prod_congr rfl fun i _ ↦ (ite_eq_left rfl).symm)
  simp only [e1, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_cases hx : ∏ i, μ i (x i) = 0
  · rw [hx, mul_zero, mul_zero]
  have pos (i : I) : 0 < μ i (x i) :=
    (h0 i (x i)).lt_of_ne' (prod_ne_zero_iff.mp hx i (mem_univ i))
  rw [num, ← card_powersetCard]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) * _) (congrArg card ?_)
  ext S
  simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
  rw [and_comm]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  simp only [mem_clear, mem_univ, true_and, true_implies]
  exact forall_congr' fun k ↦ ⟨fun h hk hA ↦ h ⟨⟨rfl, pos i⟩, ⟨rfl, pos k⟩, hk.symm, hA⟩,
    fun h hA ↦ h hA.2.2.1.symm hA.2.2.2⟩

/-- **Sets of clear rows.** -/
theorem choose_le {m : ℕ} (hm : 3000 * m ≤ Fintype.card I) (h0 : ∀ i v, 0 ≤ μ i v)
    (h1 : ∀ i, ∑ v, μ i v = 1)
    (h2 : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤
      ∑ S ∈ powersetCard m univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i) := by
  rw [← moment_common h0 m]
  exact choose_le_moment (system_common h0 h1 h2) hm

omit [Fintype I] [∀ i, Fintype (V i)] in
lemma common_self (i : I) (v : V i) : common μ i ⟨i, v⟩ = μ i v := ite_eq_left rfl

omit [Fintype I] [∀ i, Fintype (V i)] in
lemma commonGraph_adj {i k : I} {u : V i} {v : V k} (hu : 0 < μ i u) (hv : 0 < μ k v)
    (hik : i ≠ k) : (commonGraph μ G).Adj (i, ⟨i, u⟩) (k, ⟨k, v⟩) ↔ G.Adj ⟨i, u⟩ ⟨k, v⟩ :=
  ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨⟨rfl, hu⟩, ⟨rfl, hv⟩, hik, h⟩⟩

lemma sum_half (i : I) (A : Set (Σ i, V i)) :
    (∑ p, if p ∈ A then common μ i p else 0) = ∑ v with ⟨i, v⟩ ∈ A, μ i v := by
  rw [sum_filter, ← sum_common i fun p ↦ if p ∈ A then μ p.1 p.2 else 0]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [common]
  split_ifs <;> rfl

/-- **Equality.** -/
theorem eq_iff {m : ℕ} (hm : 2 ≤ m) (hn : 3000 * m ≤ Fintype.card I) (h0 : ∀ i v, 0 ≤ μ i v)
    (h1 : ∀ i, ∑ v, μ i v = 1)
    (h2 : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    (∑ S ∈ powersetCard m univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i)) =
          ((Fintype.card I).choose m : ℝ) / 2 ^ m ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i k, 0 < k → k ≤ m → (σ ^ k) i ≠ i) ∧
        (∀ i, ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        ∀ i u k v, i ≠ k → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i)) := by
  rw [← moment_common h0 m, moment_eq_iff (system_common h0 h1 h2) hm hn]
  constructor
  · rintro ⟨σ, A, hR, h3⟩
    refine ⟨σ, fun i ↦ {v | ⟨i, v⟩ ∈ A i}, h3, fun i ↦ ?_, fun i u k v hik hu hv ↦ ?_⟩
    · rw [← hR.half i, sum_half]
      rfl
    · rw [← commonGraph_adj hu hv hik]
      exact hR.adj i ⟨i, u⟩ k ⟨k, v⟩ (by rwa [common_self]) (by rwa [common_self])
  · rintro ⟨σ, A, h3, h4, h5⟩
    refine ⟨σ, fun _ ↦ {p | p.2 ∈ A p.1}, ⟨fun i ↦ ?_, ?_⟩, h3⟩
    · rw [sum_half, ← h4 i]
      rfl
    · rintro i ⟨i', u⟩ k ⟨k', v⟩ hu hv
      obtain rfl : i' = i := by_contra fun h6 ↦ hu.ne' (ite_eq_right h6)
      obtain rfl : k' = k := by_contra fun h6 ↦ hv.ne' (ite_eq_right h6)
      rw [common_self] at hu hv
      by_cases hik : i' = k'
      · subst hik
        have h6 : i' ≠ σ i' := (h3 i' 1 one_pos (by omega)).symm
        exact iff_of_false (fun hA ↦ hA.2.2.1 rfl) (by tauto)
      · rw [commonGraph_adj hu hv hik]
        exact h5 i' u k' v hik hu hv

end ClearSets
