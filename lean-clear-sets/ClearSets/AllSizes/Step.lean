module

public import ClearSets.ManyClear.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sets of at most half of the rows

`prod_le_moment`: with all loads at most `1 / 2`, the steps from `j` to `j + 1` clear rows give the
value of the polynomial `X * (X - 1) * ⋯ * (X - m + 1) / m!` at `X = n / 2` as a lower bound.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}

/-- **Sets of `m ≤ n / 2 + 1` clear rows.** -/
theorem prod_le_moment (h : System μ G) {m : ℕ} (hm : 2 * m ≤ Fintype.card I + 2) :
    (∏ i ∈ range m, ((Fintype.card I : ℝ) / 2 - i)) / m.factorial ≤ moment μ G univ m := by
  rw [div_le_iff₀ (by positivity)]
  induction m with
  | zero =>
    have e : num G univ 0 = fun _ ↦ 1 := funext fun x ↦ by simp [num]
    simp [moment, e, mean_const h.law]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := growth_univ h j
    have h3 : (2 * (j + 1) : ℝ) ≤ Fintype.card I + 2 := by exact_mod_cast hm
    have h4 : (0 : ℝ) ≤ Fintype.card I / 2 - j := by linarith
    have h5 := mul_nonneg (excess_nonneg h) (moment_nonneg (G := G) h.law univ j)
    have h6 := mul_le_mul_of_nonneg_right h1 h4
    have h7 : (Fintype.card I / 2 - j : ℝ) * moment μ G univ j ≤
        (j + 1) * moment μ G univ (j + 1) := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) j.factorial)
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    linarith

end ClearSets
