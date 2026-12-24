module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring

/-!
# Sums over matchings

A matching is a finite set of pairs without repeated points. `matchingSum x c s` is the sum over
all matchings `M` in `s` of `x ^ (#s - 2 * #M)` times the product of `c e` over the pairs `e` in
`M`.

* `matchingSum_eq`: remove one point of `s`.
-/

@[expose] public section

namespace MoreClearRows

open Finset
open scoped Classical

variable {I R : Type*} [CommRing R]

/-- Every pair has two points, and no point is in two pairs. -/
def IsMatching (M : Finset (Sym2 I)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ i ∈ e, i ∈ f → e = f

/-- The sum over all matchings in `s`. -/
noncomputable def matchingSum (x : R) (c : Sym2 I → R) (s : Finset I) : R :=
  ∑ M ∈ s.sym2.powerset with IsMatching M, x ^ (#s - 2 * #M) * ∏ e ∈ M, c e

variable {x : R} {c : Sym2 I → R} {s : Finset I} {M : Finset (Sym2 I)}

lemma mem_matchings : M ∈ ({M ∈ s.sym2.powerset | IsMatching M} : Finset _) ↔
    (∀ e ∈ M, ∀ a ∈ e, a ∈ s) ∧ IsMatching M := by
  rw [mem_filter, mem_powerset]
  exact and_congr_left fun _ ↦ forall₂_congr fun e _ ↦ mem_sym2_iff

lemma IsMatching.subset {N : Finset (Sym2 I)} (h : IsMatching M) (hN : N ⊆ M) : IsMatching N :=
  ⟨fun e he ↦ h.1 e (hN he), fun e he f hf ↦ h.2 e (hN he) f (hN hf)⟩

lemma IsMatching.two_mul_card_le (h : IsMatching M) (hM : ∀ e ∈ M, ∀ a ∈ e, a ∈ s) :
    2 * #M ≤ #s := by
  have h1 : #(M.biUnion Sym2.toFinset) = 2 * #M := by
    rw [card_biUnion fun e he f hf hef ↦ disjoint_left.mpr fun a ha hb ↦
        hef (h.2 e he f hf a (Sym2.mem_toFinset.mp ha) (Sym2.mem_toFinset.mp hb)),
      sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e (h.1 e he), sum_const,
      smul_eq_mul, mul_comm]
  rw [← h1]
  refine card_le_card fun a ha ↦ ?_
  obtain ⟨e, he, hea⟩ := mem_biUnion.mp ha
  exact hM e he a (Sym2.mem_toFinset.mp hea)

lemma matchingSum_empty : matchingSum x c (∅ : Finset I) = 1 := by
  have h : ({M ∈ (∅ : Finset I).sym2.powerset | IsMatching M} : Finset _) = {∅} := by
    ext M
    rw [mem_matchings, mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      refine eq_empty_of_forall_notMem fun e he ↦ ?_
      induction e with | _ a b => exact absurd (h1 _ he a (Sym2.mem_mk_left a b)) (notMem_empty a)
    · rintro rfl
      exact ⟨fun e he ↦ absurd he (notMem_empty e), fun e he ↦ absurd he (notMem_empty e),
        fun e he ↦ absurd he (notMem_empty e)⟩
  rw [matchingSum, h, sum_singleton]
  simp

/-- Add a pair of two new points. -/
lemma IsMatching.insert [DecidableEq I] {i j : I} (hij : i ≠ j) (h : IsMatching M)
    (hM : ∀ e ∈ M, i ∉ e ∧ j ∉ e) : IsMatching (insert s(i, j) M) := by
  have key {e : Sym2 I} (he : e ∈ M) {a : I} (ha : a ∈ s(i, j)) (hb : a ∈ e) : False := by
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    exacts [(hM e he).1 hb, (hM e he).2 hb]
  refine ⟨fun e he ↦ ?_, fun e he f hf a ha hb ↦ ?_⟩
  · rcases mem_insert.mp he with rfl | he
    exacts [fun h1 ↦ hij (Sym2.mk_isDiag_iff.mp h1), h.1 e he]
  · rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
    exacts [rfl, (key hf ha hb).elim, (key he hb ha).elim, h.2 e he f hf a ha hb]

/-- **Remove one point.** -/
theorem matchingSum_eq [DecidableEq I] {i : I} (hi : i ∈ s) :
    matchingSum x c s = x * matchingSum x c (s.erase i) +
      ∑ j ∈ s.erase i, c s(i, j) * matchingSum x c ((s.erase i).erase j) := by
  have hs := card_erase_add_one hi
  rw [matchingSum, ← sum_filter_add_sum_filter_not _ fun M ↦ ∀ e ∈ M, i ∉ e]
  congr 1
  · rw [matchingSum, mul_sum]
    refine sum_congr ?_ fun M hM ↦ ?_
    · ext M
      rw [mem_filter, mem_matchings, mem_matchings]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun e he a ha ↦ mem_erase.mpr ⟨fun h4 ↦ h3 e he (h4 ▸ ha), h1 e he a ha⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun e he a ha ↦ mem_of_mem_erase (h1 e he a ha), h2⟩,
          fun e he h3 ↦ notMem_erase i s (h1 e he i h3)⟩
    · obtain ⟨h1, h2⟩ := mem_matchings.mp hM
      have h3 := h2.two_mul_card_le h1
      rw [show #s - 2 * #M = #(s.erase i) - 2 * #M + 1 by omega]
      ring
  · simp only [matchingSum, mul_sum]
    rw [sum_sigma']
    symm
    refine sum_bij (fun (p : Σ _ : I, Finset (Sym2 I)) _ ↦ insert s(i, p.1) p.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, N⟩ hp
      obtain ⟨hj, hN⟩ := mem_sigma.mp hp
      obtain ⟨h1, h2⟩ := mem_matchings.mp hN
      refine mem_filter.mpr ⟨mem_matchings.mpr ⟨fun e he a ha ↦ ?_, h2.insert
        (ne_of_mem_erase hj).symm fun e he ↦ ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩⟩, fun h3 ↦ ?_⟩
      · rcases mem_insert.mp he with rfl | he
        · rcases Sym2.mem_iff.mp ha with rfl | rfl
          exacts [hi, mem_of_mem_erase hj]
        · exact mem_of_mem_erase (mem_of_mem_erase (h1 e he a ha))
      · exact notMem_erase i s (mem_of_mem_erase (h1 e he i h3))
      · exact notMem_erase j _ (h1 e he j h3)
      · exact h3 _ (mem_insert_self _ _) (Sym2.mem_mk_left i j)
    · rintro ⟨j, N⟩ hp ⟨j', N'⟩ hp' h
      obtain ⟨hj, hN⟩ := mem_sigma.mp hp
      obtain ⟨hj', hN'⟩ := mem_sigma.mp hp'
      have key {j : I} {N : Finset (Sym2 I)} (h1 : N ∈
          ({M ∈ ((s.erase i).erase j).sym2.powerset | IsMatching M} : Finset _)) (k : I) :
          s(i, k) ∉ N := fun h2 ↦ notMem_erase i s
        (mem_of_mem_erase ((mem_matchings.mp h1).1 _ h2 i (Sym2.mem_mk_left i k)))
      simp only at h hN hN'
      have h1 : s(i, j) ∈ insert s(i, j') N' := h ▸ mem_insert_self _ _
      obtain rfl : j = j' :=
        Sym2.congr_right.mp ((mem_insert.mp h1).resolve_right (key hN' j))
      have h2 : N = N' := by
        rw [← erase_insert (key hN j), h, erase_insert (key hN' j)]
      rw [h2]
    · intro M hM
      obtain ⟨hM, h3⟩ := mem_filter.mp hM
      obtain ⟨h1, h2⟩ := mem_matchings.mp hM
      push Not at h3
      obtain ⟨e, he, hie⟩ := h3
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hie
      have hj : j ∈ s.erase i := mem_erase.mpr
        ⟨fun h4 ↦ h2.1 _ he (Sym2.mk_isDiag_iff.mpr h4.symm), h1 _ he j (Sym2.mem_mk_right i j)⟩
      refine ⟨⟨j, M.erase s(i, j)⟩, mem_sigma.mpr ⟨hj, mem_matchings.mpr
        ⟨fun f hf a ha ↦ ?_, h2.subset (erase_subset _ _)⟩⟩, insert_erase he⟩
      obtain ⟨hf1, hf2⟩ := mem_erase.mp hf
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h1 f hf2 a ha⟩⟩
      · rintro rfl
        exact hf1 (h2.2 f hf2 _ he a ha (Sym2.mem_mk_right i a))
      · rintro rfl
        exact hf1 (h2.2 f hf2 _ he a ha (Sym2.mem_mk_left a j))
    · rintro ⟨j, N⟩ hp
      obtain ⟨hj, hN⟩ := mem_sigma.mp hp
      obtain ⟨h1, h2⟩ := mem_matchings.mp hN
      have h3 : s(i, j) ∉ N := fun h4 ↦ notMem_erase i s
        (mem_of_mem_erase (h1 _ h4 i (Sym2.mem_mk_left i j)))
      have h4 : #((s.erase i).erase j) + 1 = #(s.erase i) := card_erase_add_one hj
      simp only at h1 h2 ⊢
      rw [prod_insert h3, card_insert_of_notMem h3,
        show #s - 2 * (#N + 1) = #((s.erase i).erase j) - 2 * #N by omega]
      ring

end MoreClearRows
