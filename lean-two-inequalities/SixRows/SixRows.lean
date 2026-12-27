import ChargeJoin
import Redistribute

namespace ChargeJoin
open Finset Five TwoInequalities
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ}

theorem funded (sys : IsSystem G m) : Funding G m :=
  fun P _ ↦ Redistribute.funding sys (subset_univ P)

/-- The second deletion inequality on six rows, with the original v2 hypotheses. -/
theorem six (sys : IsSystem G m) (hc : Fintype.card R = 6) : SecondInequality G m :=
  six_of_funding sys hc (funded sys)

#check @six
#print IsSystem
#print SecondInequality
#print axioms Redistribute.funding
#print axioms funded
#print axioms six
end ChargeJoin
