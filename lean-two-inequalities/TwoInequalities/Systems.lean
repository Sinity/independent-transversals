module

public import FreeLabel.Choices
public import TwoInequalities.MatchingSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Systems of rows

The count of a system is at least the matching sum of its link masses, as long as the matching sums
are positive. Row `r` may have a free label of mass `z r`.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem adj_of_conflict_ne_zero {u v : Σ r, L r} (h : conflict G v u ≠ 0) :
    u.1 ≠ v.1 ∧ G.Adj v u := by
  by_contra hne
  exact h (ite_eq_right hne)

/-- The mass of the conflicts between the rows `b` and `c`. -/
noncomputable def link (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (b c : R) : ℝ :=
  ∑ a, ∑ a', m ⟨b, a⟩ * (conflict G ⟨b, a⟩ ⟨c, a'⟩ * m ⟨c, a'⟩)

omit [Fintype R] in
theorem link_symm (b c : R) : link G m b c = link G m c b := by
  rw [link, sum_comm, link]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
  rw [conflict_symm]
  ring

omit [Fintype R] in
theorem link_nonneg (hm : ∀ v, 0 ≤ m v) (b c : R) : 0 ≤ link G m b c :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (hm _) (mul_nonneg (conflict_nonneg _ _) (hm _))

/-- The rows have links of total mass at most `2`. -/
theorem sum_link_le (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (b : R) : ∑ c, link G m b c ≤ 2 := by
  simp only [link]
  rw [sum_comm, ← rows b]
  refine sum_le_sum fun a _ ↦ ?_
  simp only [← mul_sum]
  refine mul_le_of_le_one_right (hm _) ?_
  simpa only [Fintype.sum_sigma] using load ⟨b, a⟩

/-- The expansion of a count at the row `b`, with the labels in conflict in the other rows. -/
theorem count_eq_sub (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) {b : R} (hb : b ∈ A) :
    count G m z A = (z b + 2) * count G m z (A.erase b) -
      ∑ a, m ⟨b, a⟩ * blocked G m z (A.erase b) ⟨b, a⟩ := by
  rw [count_eq hb]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, rows]
  ring

omit [Fintype R] in
theorem sum_mul_link (b : R) (f : R → ℝ) : ∑ a, m ⟨b, a⟩ * ∑ c ∈ A, ∑ a',
    conflict G ⟨b, a⟩ ⟨c, a'⟩ * (m ⟨c, a'⟩ * f c) = ∑ c ∈ A, link G m b c * f c := by
  simp only [mul_sum, link, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
  ring

theorem hits_eq (v : Σ r, L r) :
    hits G m z A v = ∑ c ∈ A, ∑ a, conflict G v ⟨c, a⟩ * total G m z A (chosen ⟨c, a⟩) := by
  rw [hits, Fintype.sum_sigma]
  refine (sum_subset (subset_univ A) fun c _ hc ↦ sum_eq_zero fun a _ ↦ ?_).symm
  rw [total_chosen_of_notMem hc, mul_zero]

/-- The union bound for the row `b`. -/
theorem le_count (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) {b : R}
    (hb : b ∈ A) : (z b + 2) * count G m z (A.erase b) -
      ∑ c ∈ A.erase b, link G m b c * count G m z ((A.erase b).erase c) ≤ count G m z A := by
  rw [count_eq_sub rows hb, ← sum_mul_link]
  refine sub_le_sub_left (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hm _)) _
  refine (blocked_le_hits hm hz _).trans ?_
  rw [hits_eq]
  exact sum_le_sum fun c hc ↦ sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
    (total_chosen_le hm hz (u := ⟨c, a'⟩) hc) (conflict_nonneg _ _)

/-- Compare the quotients of the counts and of the matching sums, for one row more. -/
theorem matchingSum_mul_count_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (pos : ∀ B ⊆ A, 0 < matchingSum (fun r ↦ z r + 2) (link G m) B) {b : R} (hb : b ∈ A) :
    matchingSum (fun r ↦ z r + 2) (link G m) A * count G m z (A.erase b) ≤
      count G m z A * matchingSum (fun r ↦ z r + 2) (link G m) (A.erase b) := by
  induction hn : #A using Nat.strong_induction_on generalizing A b with
  | _ n ih =>
    subst hn
    have hsub := erase_subset b A
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_count hm hz rows hb) (pos _ hsub).le)
    rw [matchingSum_eq link_symm hb, expansion, sub_mul, sub_mul, sum_mul, sum_mul]
    refine sub_le_sub (le_of_eq (by ring)) (sum_le_sum fun c hc ↦ ?_)
    have h := ih _ (card_erase_lt_of_mem hb) (fun B hB ↦ pos B (hB.trans hsub)) hc rfl
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (link_nonneg hm b c)
    linarith

omit [Fintype R] in
theorem matchingSum_zero {e : R → R → ℝ} :
    matchingSum (fun r ↦ (0 : R → ℝ) r + 2) e A = matchingSum (fun _ ↦ 2) e A := by
  simp

/-- The count is at least the matching sum of the link masses. -/
theorem matchingSum_le_count (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (pos : ∀ B ⊆ A, 0 < matchingSum (fun r ↦ z r + 2) (link G m) B) :
    matchingSum (fun r ↦ z r + 2) (link G m) A ≤ count G m z A := by
  induction A using Finset.induction_on with
  | empty => rw [matchingSum_empty, count_empty]
  | insert b A hb ih =>
    have h := matchingSum_mul_count_le hm hz rows pos (mem_insert_self b A)
    rw [erase_insert hb] at h
    have h1 := ih fun B hB ↦ pos B (hB.trans (subset_insert b A))
    have h2 := pos A (subset_insert b A)
    have h3 := pos _ subset_rfl
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h1 h3.le).trans h) h2

end TwoInequalities
