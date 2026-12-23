module

public import ClearRows.NearRing.Main

/-!
# Only the ring has no gap

If the probability of the missing ring conflicts is zero, the conflicts between labels of positive
weight are those of the ring.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

omit [NeZero n] in
lemma lack_nonneg (h : Rows P a) (j : ZMod n) (u v : V) :
    0 ≤ P j u * P (j + 1) v * lack G a j u v :=
  mul_nonneg (mul_nonneg (h.nonneg j u) (h.nonneg _ v)) (by rw [lack]; split_ifs <;> norm_num)

lemma missing_nonneg (h : Rows P a) : 0 ≤ missing G a P :=
  sum_nonneg fun j _ ↦ sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ lack_nonneg h j u v

/-- **The case of equality.** -/
theorem adj_iff (h : Rows P a) (h0 : missing G a P = 0) (h1 : surplus G a P ≤ 0) {i k : ZMod n}
    (hik : i ≠ k) {u v : V} (hu : P i u ≠ 0) (hv : P k v ≠ 0) :
    G.Adj u v ↔ (k = i + 1 ∧ a i u = false ∧ a k v = true) ∨
      (i = k + 1 ∧ a k v = false ∧ a i u = true) := by
  have ring {j : ZMod n} {u v : V} (hu : P j u ≠ 0) (hv : P (j + 1) v ≠ 0) (hau : a j u = false)
      (hav : a (j + 1) v = true) : G.Adj u v := by
    by_contra hA
    have e1 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      lack_nonneg h j u v).mp h0 j (mem_univ _)
    have e2 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      lack_nonneg h j u v).mp e1 u (mem_univ _)
    have e3 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ lack_nonneg h j u v).mp e2 v (mem_univ _)
    simp [lack, hau, hav, hA, hu, hv] at e3
  have none {i k : ZMod n} (hlt : i.val < k.val) {u v : V} (hu : P i u ≠ 0) (hv : P k v ≠ 0) :
      ¬ Added G a i k u v := fun hA ↦ by
    have e0 (u v : V) : 0 ≤ P i u * P k v * if Added G a i k u v then (1 : ℝ) else 0 :=
      mul_nonneg (mul_nonneg (h.nonneg i u) (h.nonneg k v)) (by split_ifs <;> norm_num)
    have e1 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ extra_nonneg h p.1 p.2).mp
      (h1.antisymm (sum_nonneg fun p _ ↦ extra_nonneg h p.1 p.2)) (i, k) (by simp [hlt])
    have e2 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ e0 u v).mp e1 u
      (mem_univ _)
    have e3 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ e0 u v).mp e2 v (mem_univ _)
    simp [hA, hu, hv] at e3
  constructor
  · intro hA
    have hp : place i (a i u) = place k (a k v) := by
      by_contra hp
      have hne : i.val ≠ k.val := fun e ↦ hik (ZMod.val_injective n e)
      rcases hne.lt_or_gt with hlt | hlt
      · exact none hlt hu hv ⟨hA, hp⟩
      · exact none hlt hv hu ⟨hA.symm, Ne.symm hp⟩
    cases hau : a i u <;> cases hav : a k v <;> simp only [place, hau, hav, Bool.false_eq_true,
      ite_true, ite_false] at hp
    · exact absurd hp hik
    · exact .inl ⟨by rw [hp, sub_add_cancel], rfl, rfl⟩
    · exact .inr ⟨by rw [← hp, sub_add_cancel], rfl, rfl⟩
    · exact absurd (sub_left_injective hp) hik
  · rintro (⟨rfl, hau, hav⟩ | ⟨rfl, hav, hau⟩)
    · exact ring hu hv hau hav
    · exact (ring hv hu hav hau).symm

end ClearRows.NearRing
