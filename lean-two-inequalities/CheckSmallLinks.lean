module

public import FreeDefinitions
import Check
import CheckFree
import FreeLabel.Criterion
import FreeLabel.SmallLinks
import Mathlib.Tactic

/-!
# Free labels, small link masses

The part of Theorem 6.10 of the paper "Two inequalities for counting independent transversals" with
free labels: `small_links_sum` is the inequality (6.4), `small_links_row` gives one good row and
`small_links_prod` the bound for the count. The second inequality is `small_links` in `Check.lean`.
The definitions are in `Definitions.lean` and `FreeDefinitions.lean`.
-/

public section

open Finset
open scoped Classical

universe u v

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

theorem small_links_sum (hG : IsSystem G m) (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) := by
  simp only [count_eq_count, div_div_eq_mul_div, mul_div_assoc]
  exact FreeLabel.sum_sub_nonneg_of_state (state_of_links hG nonneg rows links) hG.nonneg hz hG.rows _

theorem small_links_row [Nonempty R] (hG : IsSystem G m) (x : R → R → ℝ)
    (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c) (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  goodRow_of_pathIneq hG hz (small_links_sum G m hG x nonneg rows links z hz)

theorem small_links_prod (hG : IsSystem G m) (x : R → R → ℝ)
    (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c) (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ := by
  rw [count_eq_count]
  exact FreeLabel.prod_root_le_count_of_sum hG.nonneg (fun A w hw ↦
    FreeLabel.sum_sub_nonneg_of_state (state_of_links hG nonneg rows links) hG.nonneg hw hG.rows A) hz

#print axioms small_links_sum
#print axioms small_links_row
#print axioms small_links_prod
