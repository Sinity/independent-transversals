import Marks.General

/-! # Numbers of marked rows, Theorem 1.1 and the table after Theorem 3.1 -/

open Finset

namespace Marks

/-- Rows, a length of the ring, and the number of marked rows that it forces. -/
def cases : List (ℕ × ℕ × ℕ) :=
  [(4, 4, 1), (7, 4, 2), (8, 4, 3), (11, 4, 4), (13, 4, 5), (20, 5, 8), (40, 5, 16), (100, 15, 44)]

lemma table : ∀ a ∈ cases, ∀ q' < a.2.2, 1 ≤ R a.1 a.2.1 q' := by
  decide +kernel

/-- The numbers of marked rows in the table of the paper are needed. -/
theorem marked_table {n L q : ℕ} (h : (n, L, q) ∈ cases) {c : ℝ} (hc : 0 < c)
    (C : Certificate n c) : ∃ i, 0 < C.a i ∧ (C.term i).Free ∧ q ≤ #(C.term i).marked := by
  have h2 : ∀ a ∈ cases, 2 ≤ a.2.1 ∧ a.2.1 ≤ a.1 := by decide
  exact marked (h2 _ h).1 (h2 _ h).2 (table _ h) hc C

/-- **Theorem 1.1.** A certificate of cost at most eight for a positive bound at eight rows has a term
without conflicts with at least three marked rows. -/
theorem three_marked {c : ℝ} (hc : 0 < c) (C : Certificate 8 c) :
    ∃ i, 0 < C.a i ∧ (C.term i).Free ∧ 3 ≤ #(C.term i).marked :=
  marked_table (L := 4) (by decide) hc C

/-- Theorem 1.1 for an identity that is assumed for all systems with loads at most one half. -/
theorem three_marked_all {c : ℝ} (hc : 0 < c) {ι : Type} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (T : ι → Term 8) (hT : ∀ i, (T i).cost ≤ 8)
    (h : ∀ (V : Type) [Fintype V] (S : Sys 8 V), (∀ x, S.load x ≤ 1 / 2) →
      S.F - c = ∑ i, a i * S.val (T i)) :
    ∃ i, 0 < a i ∧ (T i).Free ∧ 3 ≤ #(T i).marked :=
  marked_all (L := 4) (by norm_num) (by norm_num) (table (8, 4, 3) (by decide)) hc a ha T hT h

/-- **Lemma 2.1**, the values. -/
theorem values : R 8 4 0 = 1 ∧ R 8 4 1 = 19 / 14 ∧ R 8 4 2 = 73 / 70 ∧ R 8 4 3 = 18 / 35 ∧
    R 8 4 4 = 4 / 35 := by
  decide +kernel

end Marks
