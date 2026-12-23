module

public import DegreeTwo.OneRow
public import DegreeTwo.Catalogue

@[expose] public section

/-!
# The bound for all numbers of rows, and a reduction

`MainBound` is the degree-two count for every positive number of rows. It is
proved in `DegreeTwo.Theorems`, as `mainBound`. `mainBound_of_restricted` is a
reduction to graphs with restricted donors; `catalogue_of_mainBound` links
`MainBound` to the Left to Solve statement.
-/

namespace DegreeTwo
open OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- At least `2^(n+1)` independent transversals, for every `n ≥ 1`. -/
def MainBound : Prop := ∀ n, 1 ≤ n → BoundAt n

/-- It suffices to prove the bound for graphs with at least four rows in which
every row satisfies the donor restriction, assuming the bound for fewer rows. -/
theorem mainBound_of_restricted
    (h : ∀ (R : Type) [Fintype R] (G : Graph R), 4 ≤ Fintype.card R →
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) →
      (∀ r, AllowedDonors G r) → Bound G) : MainBound := by
  intro n hn
  by_contra hc
  obtain ⟨R, inst, G, h4, hnb, hmin, hall⟩ := minimal_counterexample ⟨n, hn, hc⟩
  exact hnb (h R G h4 hmin hall)

/-- `MainBound` implies the catalogue inequality at `d = 2`. -/
theorem catalogue_of_mainBound (h : MainBound) (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n × Fin (2 * 2))) (hdeg : ∀ v, degree G v ≤ 2) :
    2 * 2 ^ n ≤ transversalCount n 2 G :=
  catalogue_of_bound G hdeg (h n hn (Fin n) (ofSimple G hdeg) (by simp))

end DegreeTwo
