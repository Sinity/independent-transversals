module

public import SoftConflicts.Remarks

/-!
# Remarks in the paper *Independent transversals with soft conflicts*

There are `n` rows of `2 * d` labels, and one label is chosen from every row. The statements use
Mathlib only.
-/

@[expose] public section

namespace CheckRemarks

open Finset
open scoped Classical

variable {n d : ℕ}

/-- The number of conflicts in the choice `x`, one for each pair of rows whose labels are
adjacent. -/
noncomputable def conflicts (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (p.1, x p.1) (p.2, x p.2)}

/-- The sum of `(1 - u) ^ (number of conflicts)` over all choices of one label from each row. -/
noncomputable def total (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) : ℝ :=
  ∑ x : Fin n → Fin (2 * d), (1 - u) ^ conflicts G x

/-- The mean number of conflicts of a choice. -/
noncomputable def average (G : SimpleGraph (Fin n × Fin (2 * d))) : ℝ :=
  (∑ x : Fin n → Fin (2 * d), (conflicts G x : ℝ)) / (2 * d) ^ n

/-- **Random edges** (Section 1). If every edge of `G` is kept independently with probability `u`,
the set `A` of edges is left with probability `u ^ |A| * (1 - u) ^ (|E| - |A|)`. The expected number
of choices without a conflict is `total G u`. -/
theorem total_eq_expected (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) :
    total G u = ∑ A ∈ G.edgeFinset.powerset, u ^ #A * (1 - u) ^ (#G.edgeFinset - #A) *
      #{x : Fin n → Fin (2 * d) |
        conflicts (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n × Fin (2 * d))))) x = 0} :=
  SoftConflicts.total_eq_expected G u

/-- **Jensen's inequality** (Section 1), for every `u < 1`. -/
theorem jensen (pos : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d))) {u : ℝ} (lt_one : u < 1) :
    (2 * d) ^ n * (1 - u) ^ average G ≤ total G u :=
  SoftConflicts.jensen pos G lt_one

/-- **The simple bound** (Section 1). If every label has at most `d` neighbours in other rows and
`0 ≤ u < 1`, then `total G u` is at least `(2 * d) ^ n * (1 - u) ^ (n / 4)`. -/
theorem simple_bound (pos : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (degree : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) {u : ℝ} (nonneg : 0 ≤ u)
    (lt_one : u < 1) : (2 * d) ^ n * (1 - u) ^ ((n : ℝ) / 4) ≤ total G u :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
    (SoftConflicts.average_le pos degree)) (by positivity)).trans (jensen pos G lt_one)

/-- **Two rows** (Section 7). `c a b` is the conflict of the label `a` of the first row with the
label `b` of the second. If all loads of the first row are `1 / 2`, then the mean of `1 - u * c` is
`1 - u / 2`, whatever else `c` is. -/
theorem two_rows (pos : 1 ≤ d) (c : Fin (2 * d) → Fin (2 * d) → ℝ)
    (load : ∀ a, (∑ b, c a b) / (2 * d) = 1 / 2) (u : ℝ) :
    (∑ a, ∑ b, (1 - u * c a b)) / (2 * d) ^ 2 = 1 - u / 2 :=
  SoftConflicts.two_rows pos c load u

end CheckRemarks

#print axioms CheckRemarks.total_eq_expected
#print axioms CheckRemarks.jensen
#print axioms CheckRemarks.simple_bound
#print axioms CheckRemarks.two_rows
