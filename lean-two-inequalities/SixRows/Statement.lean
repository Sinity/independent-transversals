import Check
import SixRows

open scoped Classical in
/-- The deletion statement in terms of actual counts, without any auxiliary hypotheses. -/
theorem six_rows_reciprocal {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    (∀ r, 0 < count G m 0 (Finset.univ.erase r)) ∧
      ∑ r, 1 / count G m 0 (Finset.univ.erase r) ≤ 1 :=
  ChargeJoin.six sys hc

#print axioms six_rows_reciprocal
