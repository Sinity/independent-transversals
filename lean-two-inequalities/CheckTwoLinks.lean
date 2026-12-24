module

public import FreeDefinitions
import Check
import CheckFree
import FreeLabel.Criterion
import FreeLabel.TwoLinks
import Mathlib.Tactic

/-!
# Free labels, rows linked to at most two others

Theorem 6.7 of the paper "Two inequalities for counting independent transversals": `two_links_sum`
is the inequality (6.4), `two_links_row` gives one good row and `two_links_prod` the bound for the
count.
The definitions are in `Definitions.lean` and `FreeDefinitions.lean`.
-/

public section

open Finset
open scoped Classical

universe u v

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

private theorem card_link_le (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) (b : R) :
    #{c | TwoInequalities.link G m b c ≠ 0} ≤ 2 := by
  refine le_trans ?_ (two b)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun c hc ↦ ?_) (Set.toFinite _)
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hc).2
  obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨h1, h2⟩ := TwoInequalities.adj_of_conflict_ne_zero (left_ne_zero_of_mul
    (right_ne_zero_of_mul ha'))
  change (rowGraph G).Adj b c
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h1.symm, Or.inl ⟨a, a', h2⟩⟩

theorem two_links_sum (hG : IsSystem G m) (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) := by
  simp only [count_eq_count, div_div_eq_mul_div, mul_div_assoc]
  exact FreeLabel.sum_sub_nonneg_of_two_links hG.nonneg hz hG.rows hG.load (card_link_le G m two) _

theorem two_links_row [Nonempty R] (hG : IsSystem G m)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  goodRow_of_pathIneq hG hz (two_links_sum G m hG two z hz)

theorem two_links_prod (hG : IsSystem G m) (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ := by
  rw [count_eq_count]
  exact FreeLabel.prod_root_le_count_of_sum hG.nonneg (fun A w hw ↦
    FreeLabel.sum_sub_nonneg_of_two_links hG.nonneg hw hG.rows hG.load (card_link_le G m two) A) hz

#print axioms two_links_sum
#print axioms two_links_row
#print axioms two_links_prod
