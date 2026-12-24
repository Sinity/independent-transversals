module

public import ClearRows.Triples.Draw
public import ClearSets.ManyClear.Main
import ClearSets.ManyClear.End
import MoreClearRows.MeanEquality
import MoreClearRows.ThreeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Three clear rows: equality

`three_eq_iff`: for at least seven rows, the mean number of sets of three clear rows is
`n.choose 3 / 8` exactly for the unions of rings with at least four rows each.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

section

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}

/-- The rows with the labels `(i, v)`. -/
noncomputable def toTriples (h : System μ G) : ClearRows.Triples.System I (I × V) where
  prob := lift μ
  prob_nonneg i p := by
    rw [lift]
    split_ifs
    exacts [h.nonneg _ _, le_rfl]
  sum_prob := sum_lift_eq_one h.law
  c p q := if G.Adj p q then 1 else 0
  c_eq p q := by split_ifs <;> simp
  c_symm p q := by simp only [G.adj_comm]
  c_self p := by simp

lemma expect_lift (F : (I → I × V) → ℝ) :
    ClearRows.Triples.expect (lift μ) F = mean μ fun x ↦ F fun i ↦ (i, x i) := by
  symm
  refine Fintype.sum_of_injective (fun (x : I → V) i ↦ (i, x i))
    (fun x y hxy ↦ funext fun i ↦ (Prod.ext_iff.mp (congrFun hxy i)).2) _ _ (fun x hx ↦ ?_)
      fun x ↦ ?_
  · obtain ⟨i, hi⟩ : ∃ i, (x i).1 ≠ i := by
      by_contra h2
      push Not at h2
      exact hx ⟨fun i ↦ (x i).2, funext fun i ↦ Prod.ext (h2 i).symm rfl⟩
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · exact congrArg (· * _) (prod_congr rfl fun i _ ↦ (ite_eq_left rfl).symm)

/-- In the case of equality every label has the load `1 / 2`, from one row. -/
theorem excess_eq_zero_of_three (h : System μ G) (hn : 7 ≤ Fintype.card I)
    (h1 : moment μ G univ 3 = (Fintype.card I).choose 3 / 2 ^ 3) : excess μ G = 0 := by
  have lift_ne {i : I} {p : I × V} (hp : lift μ i p ≠ 0) : p.1 = i :=
    by_contra fun h2 ↦ hp (ite_eq_right h2)
  have mass_eq (i : I) (u : V) : (toTriples h).mass i (i, u) = ∑ k, load μ G (i, u) k := by
    have h0 : load μ G (i, u) i = 0 :=
      sum_eq_zero fun v _ ↦ ite_eq_right fun hA ↦ h.row_ne (i, u) (i, v) hA rfl
    rw [← sum_erase univ h0]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mass_lift]
    rfl
  obtain ⟨h2, h3⟩ := ClearRows.Triples.of_equality (S := toTriples h) (fun i p hp ↦ by
    obtain ⟨i', u⟩ := p
    obtain rfl : i' = i := lift_ne hp
    rw [mass_eq]
    exact h.sum_load _) hn (by
    refine (expect_lift _).trans ?_
    rw [moment] at h1
    norm_num at h1 ⊢
    rw [← h1]
    refine congrArg (mean μ) (funext fun x ↦ congrArg (fun k : ℕ ↦ (k.choose 3 : ℝ)) ?_)
    simp [ClearRows.Triples.free, clear, toTriples])
  have lift_pos {i : I} {u : V} (hu : 0 < μ i u) : lift μ i (i, u) ≠ 0 := by
    rw [lift, ite_eq_left rfl]
    exact hu.ne'
  have exists_adj {i k : I} {u : V} (hk : load μ G (i, u) k ≠ 0) :
      ∃ v, G.Adj (i, u) (k, v) ∧ 0 < μ k v := by
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hk
    by_cases hA : G.Adj (i, u) (k, v)
    · rw [ite_eq_left hA] at hv
      exact ⟨v, hA, (h.nonneg k v).lt_of_ne' hv⟩
    · exact absurd (ite_eq_right hA) hv
  refine sum_eq_zero fun i _ ↦ sub_eq_zero.mpr ?_
  calc free μ G i = ∑ u, μ i u * (1 / 2) := sum_congr rfl fun u _ ↦ by
        rcases (h.nonneg i u).eq_or_lt with hu | hu
        · simp [← hu]
        have h4 : ∑ k, load μ G (i, u) k = 1 / 2 := by
          rw [← mass_eq]
          exact h2 i (i, u) (lift_pos hu)
        obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero
          (show ∑ k, load μ G (i, u) k ≠ 0 by rw [h4]; norm_num)
        obtain ⟨v, hA, hv⟩ := exists_adj hk
        have h5 : load μ G (i, u) k = 1 / 2 := by
          rw [← h4]
          refine (sum_eq_single_of_mem k (mem_univ k) fun l _ hl ↦ ?_).symm
          by_contra h6
          obtain ⟨w, hB, hw⟩ := exists_adj h6
          rcases h3 i k l (i, u) (k, v) (l, w) (h.row_ne _ _ hA) (h.row_ne _ _ hB) hl.symm
            (lift_pos hu) (lift_pos hv) (lift_pos hw) with h7 | h7
          · exact one_ne_zero ((ite_eq_left hA).symm.trans h7)
          · exact one_ne_zero ((ite_eq_left hB).symm.trans h7)
        rw [prod_eq_half (load_nonneg h.law (i, u)) (h.sum_load _) h5]
    _ = 1 / 2 := by rw [← sum_mul, h.sum_one, one_mul]

theorem moment_three_eq_iff (h : System μ G) (hn : 7 ≤ Fintype.card I) :
    moment μ G univ 3 = (Fintype.card I).choose 3 / 2 ^ 3 ↔
      ∃ σ A, Rings μ G σ A ∧ ∀ i k, 0 < k → k ≤ 3 → (σ ^ k) i ≠ i := by
  constructor
  · intro h1
    obtain ⟨r, hr⟩ := exists_target h (excess_eq_zero_of_three h hn h1)
    have hw (i k : I) : towards μ r i k ≤ 1 / 2 := by
      by_contra h2
      exact (lt_of_pair h hr (not_le.mp h2) (by norm_num) (by omega)).ne' h1
    obtain ⟨σ, A, hR⟩ := exists_rings h hr hw
    exact ⟨σ, A, hR, (hR.moment_eq_iff h.law (by omega)).mp h1⟩
  · rintro ⟨σ, A, hR, h1⟩
    exact (hR.moment_eq_iff h.law (by omega)).mpr h1

end

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)] {μ : ∀ i, V i → ℝ}
  {G : SimpleGraph (Σ i, V i)}

/-- **Three clear rows.** Equality holds exactly for the unions of rings with at least four rows
each. -/
theorem three_eq_iff (hn : 7 ≤ Fintype.card I) (h0 : ∀ i v, 0 ≤ μ i v)
    (h1 : ∀ i, ∑ v, μ i v = 1)
    (h2 : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    (∑ S ∈ powersetCard 3 univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i)) =
          ((Fintype.card I).choose 3 : ℝ) / 2 ^ 3 ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i k, 0 < k → k ≤ 3 → (σ ^ k) i ≠ i) ∧
        (∀ i, ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        ∀ i u k v, i ≠ k → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i)) := by
  rw [← moment_common h0 3, moment_three_eq_iff (system_common h0 h1 h2) hn]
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
