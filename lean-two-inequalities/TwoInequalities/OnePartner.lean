module

public import TwoInequalities.Systems
public import TwoInequalities.Transfer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Labels with all partners in one row

If every label has all its partners in one row, the count is equal to the matching sum of the link
masses, and the link masses satisfy the conditions of the transfer principle.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

/-- All partners of a label are in one other row. -/
def OnePartnerRow (G : SimpleGraph (Σ r, L r)) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1

/-- All partners of a label among the rows of `A` are in one row. -/
def OnePartnerIn (G : SimpleGraph (Σ r, L r)) (A : Finset R) : Prop :=
  ∀ u v w, u.1 ∈ A → v.1 ∈ A → w.1 ∈ A → G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem OnePartnerRow.onePartnerIn (one : OnePartnerRow G) (A : Finset R) : OnePartnerIn G A :=
  fun u v w _ _ _ ↦ one u v w

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem OnePartnerIn.mono {B : Finset R} (one : OnePartnerIn G A) (h : B ⊆ A) : OnePartnerIn G B :=
  fun u v w hu hv hw ↦ one u v w (h hu) (h hv) (h hw)

/-- No choice in the rows of `A` has two labels in conflict with `v`. -/
theorem blocked_eq_hits {v : Σ r, L r} (one : ∀ u w, u.1 ∈ A → w.1 ∈ A → G.Adj v u → G.Adj v w →
    u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 = w.1) :
    blocked G m z A v = hits G m z A v := by
  rw [eq_comm, ← sub_eq_zero, hits_sub_blocked]
  refine (total_congr (g := fun _ ↦ 0) fun x hx ↦ ?_).trans (by simp [total])
  have mem : ∀ s b, x s = some b → s ∈ A := fun s b h ↦ by
    by_contra hs
    simp [hx s hs] at h
  rw [sub_eq_zero]
  by_cases hf : Free G x v
  · rw [ite_eq_left hf]
    refine sum_eq_zero fun u _ ↦ ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    obtain ⟨h3, h4⟩ := adj_of_conflict_ne_zero h1
    have h5 : x u.1 = some u.2 := by
      by_contra h5
      exact h2 (ite_eq_right h5)
    exact hf u.1 h3 u.2 h5 h4
  · rw [ite_eq_right hf]
    unfold Free at hf
    push Not at hf
    obtain ⟨s, hs, b, hb, hadj⟩ := hf
    rw [sum_eq_single ⟨s, b⟩]
    · rw [conflict, ite_eq_left ⟨hs, hadj⟩, one_mul]
      exact ite_eq_left hb
    · intro u _ hu
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
      obtain ⟨h3, h4⟩ := adj_of_conflict_ne_zero h1
      obtain ⟨t, c⟩ := u
      have h5 : x t = some c := by
        by_contra h5
        exact h2 (ite_eq_right h5)
      obtain rfl : t = s := one ⟨t, c⟩ ⟨s, b⟩ (mem t c h5) (mem s b hb) h4 hadj h3 hs
      refine hu ?_
      exact congrArg (Sigma.mk t) (Option.some_injective _ (h5.symm.trans hb))
    · exact fun h ↦ absurd (mem_univ _) h

/-- A label whose partners are all in empty rows. -/
theorem blocked_eq_zero {v : Σ r, L r} (h : ∀ u, u.1 ≠ v.1 → G.Adj v u → u.1 ∉ A) :
    blocked G m z A v = 0 := by
  refine (total_congr (g := fun _ ↦ 0) fun x hx ↦ ite_eq_left fun s hs b hb hadj ↦ ?_).trans
    (by simp [total])
  rw [hx s (h ⟨s, b⟩ hs hadj)] at hb
  simp at hb

/-- The expansion of the count is that of the matching sum. -/
theorem count_eq_of_onePartnerIn (one : OnePartnerIn G A) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) {b : R}
    (hb : b ∈ A) : count G m z A = (z b + 2) * count G m z (A.erase b) -
      ∑ c ∈ A.erase b, link G m b c * count G m z ((A.erase b).erase c) := by
  rw [count_eq_sub rows hb, ← sum_mul_link]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [blocked_eq_hits fun u w hu hw ↦ one ⟨b, a⟩ u w hb (mem_of_mem_erase hu) (mem_of_mem_erase hw),
    hits_eq]
  congr 1
  refine sum_congr rfl fun c hc ↦ sum_congr rfl fun a' _ ↦ ?_
  by_cases h : conflict G ⟨b, a⟩ ⟨c, a'⟩ = 0
  · rw [h, zero_mul, zero_mul]
  obtain ⟨h1, h2⟩ := adj_of_conflict_ne_zero h
  rw [total_chosen (u := ⟨c, a'⟩) hc, blocked_eq_zero, sub_zero]
  intro u hu hadj huA
  have huA := mem_of_mem_erase huA
  have h3 := one ⟨c, a'⟩ u ⟨b, a⟩ (mem_of_mem_erase hc) (mem_of_mem_erase huA) hb hadj
    h2.symm hu h1.symm
  rw [h3] at huA
  exact notMem_erase b A huA

/-- The count is a polynomial in the link masses. -/
theorem count_eq_matchingSum (one : OnePartnerIn G A) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) :
    count G m z A = matchingSum (fun r ↦ z r + 2) (link G m) A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨b, hb⟩ := A.eq_empty_or_nonempty
    · rw [matchingSum_empty, count_empty]
    have hlt := card_erase_lt_of_mem hb
    rw [count_eq_of_onePartnerIn one rows hb, matchingSum_eq link_symm hb, expansion,
      ih _ hlt (one.mono (erase_subset _ _)) rfl]
    congr 1
    exact sum_congr rfl fun c hc ↦ by rw [ih _ ((card_erase_lt_of_mem hc).trans hlt)
      (one.mono ((erase_subset _ _).trans (erase_subset _ _))) rfl]

/-- The mass of the labels of row `b` with a partner in row `c`. -/
noncomputable def part (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (b c : R) : ℝ :=
  ∑ a, if ∃ a', c ≠ b ∧ G.Adj ⟨b, a⟩ ⟨c, a'⟩ then m ⟨b, a⟩ else 0

/-- The masses of the parts and of the links satisfy the conditions of the transfer principle. -/
theorem state_of_onePartnerRow (one : OnePartnerRow G) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    State (part G m) (link G m) where
  symm := link_symm
  nonneg := link_nonneg hm
  part_nonneg b c := sum_nonneg fun a _ ↦ by
    split_ifs
    exacts [hm _, le_rfl]
  part_self b := by simp [part]
  mass b := by
    simp only [part]
    rw [sum_comm, ← rows b]
    refine sum_le_sum fun a _ ↦ ?_
    by_cases h : ∃ c, ∃ a', c ≠ b ∧ G.Adj ⟨b, a⟩ ⟨c, a'⟩
    · obtain ⟨c, a', hc, hadj⟩ := h
      rw [sum_eq_single c]
      · split_ifs
        exacts [le_rfl, hm _]
      · rintro d - hd
        refine ite_eq_right ?_
        rintro ⟨a'', hd', hadj'⟩
        exact hd (one ⟨b, a⟩ ⟨d, a''⟩ ⟨c, a'⟩ hadj' hadj hd' hc)
      · exact fun h ↦ absurd (mem_univ c) h
    · push Not at h
      refine (sum_eq_zero fun c _ ↦ ite_eq_right ?_).trans_le (hm _)
      rintro ⟨a', hc, hadj⟩
      exact h c a' hc hadj
  le_part b c := by
    refine sum_le_sum fun a _ ↦ ?_
    rw [← mul_sum]
    split_ifs with h
    · refine mul_le_of_le_one_right (hm _) (le_trans ?_ (load ⟨b, a⟩))
      rw [Fintype.sum_sigma]
      exact single_le_sum (f := fun c ↦ ∑ a', conflict G ⟨b, a⟩ ⟨c, a'⟩ * m ⟨c, a'⟩)
        (fun c _ ↦ sum_nonneg fun a' _ ↦ mul_nonneg (conflict_nonneg _ _) (hm _)) (mem_univ c)
    · refine le_of_eq (mul_eq_zero_of_right _ (sum_eq_zero fun a' _ ↦ ?_))
      rw [conflict, ite_eq_right fun h' ↦ h ⟨a', h'⟩, zero_mul]
  le_mul b c := by
    rw [part, part, sum_mul_sum]
    refine sum_le_sum fun a _ ↦ sum_le_sum fun a' _ ↦ ?_
    by_cases h : c ≠ b ∧ G.Adj ⟨b, a⟩ ⟨c, a'⟩
    · rw [ite_eq_left ⟨a', h⟩, ite_eq_left ⟨a, h.1.symm, h.2.symm⟩, conflict, ite_eq_left h, one_mul]
    · rw [conflict, ite_eq_right h, zero_mul, mul_zero]
      refine mul_nonneg ?_ ?_ <;> split_ifs
      exacts [hm _, le_rfl, hm _, le_rfl]

end TwoInequalities
