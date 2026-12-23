module

public import ConstantTen.Main

@[expose] public section

/-!
# A uniform count at twice the maximum degree

`uniform_count_ten` and `component_count_ten` (in `ConstantTen.Main`) give at least `(d / 10) ^ n`
independent transversals for all `n` and `d`, in total and in every component under changes in one
row. This leaves the sharp bound in Conjecture 4 unresolved. The theorems below have the weaker
constant 20.
-/

namespace Transversals
open OMA.S_independent_transversals_count_at_twice_maximum_degree

variable {n d : ℕ}

private theorem twentieth_le (n d : ℕ) : ((d : ℝ) / 20) ^ n ≤ (d / 10) ^ n := by
  gcongr
  norm_num

/-- At least `(d / 20) ^ n` independent transversals. -/
theorem uniform_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d) :
    ((d : ℝ) / 20)^n ≤ (transversalCount n d G : ℝ) :=
  (twentieth_le n d).trans (uniform_count_ten hn hd G hdeg)

/-- The same bound in every component under changes in one row. -/
theorem component_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d)
    (X : State n d) (hx : X ∈ full (allStates G)) :
    ((d : ℝ) / 20)^n ≤ ((component G X).card : ℝ) :=
  (twentieth_le n d).trans (component_count_ten hn hd G hdeg X hx)

end Transversals
