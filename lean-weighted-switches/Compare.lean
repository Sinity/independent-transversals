module

import NotH2
import all OMAReductions.R_independent_transversals_count_at_twice_maximum_degree_R1
import Batteries.Tactic.OpenPrivate

/-! Compares the statements copied into `NotH2.lean` with the published reduction. -/

open OMA

/-- The copy of `H2` is the original. -/
theorem H2_same : NotH2.H2 = R_independent_transversals_count_at_twice_maximum_degree_R1.H2 := rfl

theorem not_H2_original : ¬ R_independent_transversals_count_at_twice_maximum_degree_R1.H2 :=
  NotH2.not_H2

open private SignCondition count from
  OMAReductions.R_independent_transversals_count_at_twice_maximum_degree_R1

/-- `SecondCondition` is the private `SignCondition` of the reduction, for all its graphs. -/
theorem second_same : NotH2.SecondCondition ↔
    ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d → ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) → SignCondition n (count G) := Iff.rfl

#print axioms NotH2.not_H2
#print axioms NotH2.not_secondCondition
#print axioms not_H2_original
#print axioms second_same
