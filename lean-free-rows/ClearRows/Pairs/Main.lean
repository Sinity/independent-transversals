module

public import ClearRows.Systems.Conflicts
import ClearRows.Pairs.Large
import ClearRows.Sets.Main
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# The bound for sets of two rows

* `choose_two_le`: the mean number of sets of two clear rows is at least
  `n.choose 2 / 4`. For at most five rows this follows from the certificates.
-/

@[expose] public section

namespace ClearRows.Pairs

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {w : I → V → ℝ}

/-- **The bound for sets of two rows.** -/
theorem choose_two_le (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) :
    ((Fintype.card I).choose 2 : ℝ) / 2 ^ 2 ≤ mean w fun x ↦ ((clearRows G x).choose 2 : ℝ) := by
  rcases Nat.lt_or_ge 5 (Fintype.card I) with h | h
  · have h1 := le_mean_of_six_le w0 w1 half h
    simp only [Nat.cast_choose_two, div_eq_inv_mul _ (2 : ℝ), mean_mul_left] at h1 ⊢
    linarith
  · exact Sets.bound_of_card_le h w0 w1 half 2

end ClearRows.Pairs
