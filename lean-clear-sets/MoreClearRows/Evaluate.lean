module

public import ClearRows.Links.Heavy
public import MoreClearRows.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The polynomial `mu` as a sum over matchings

`eval_mu`: the values of `ClearRows.Links.mu`, up to a factor, are sums over matchings.
-/

@[expose] public section

namespace MoreClearRows

open Finset Polynomial ClearRows.Links

variable {I : Type*} [DecidableEq I]

lemma eval_nonneg {p : ℝ[X]} (h : Nonneg p) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ p.eval z := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun k _ ↦ mul_nonneg (h k) (pow_nonneg hz k)

lemma eval_w (z : ℝ) : w.eval z = 1 + z := by rw [w_eq, eval_add, eval_one, eval_X]

/-- With `x = c * (1 + z)` and `t = c ^ 2 * ((1 + z) ^ 2 - 1)`. -/
lemma eval_mu {q : Sym2 I → ℝ} {x z c t : ℝ} (h1 : c * (1 + z) = x)
    (h2 : c ^ 2 * ((1 + z) ^ 2 - 1) = t) (s : Finset I) :
    c ^ #s * (mu (fun i j ↦ q s(i, j)) s).eval z = matchingSum x (fun e ↦ -(t * q e)) s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [mu_empty, matchingSum_empty]
    have hs := card_erase_add_one hi
    have e : (2 * u).eval z = (1 + z) ^ 2 - 1 := by
      rw [two_mul_u, eval_sub, eval_pow, eval_w, eval_one]
    rw [mu_eq (fun i j ↦ by rw [Sym2.eq_swap]) hi, expand, matchingSum_eq hi, eval_sub, eval_mul,
      eval_mul, e, eval_w, eval_finsetSum, mul_sub, sub_eq_add_neg, mul_sum, mul_sum,
      ← sum_neg_distrib]
    congr 1
    · rw [← ih _ (by omega) (s.erase i) rfl, ← hs, ← h1]
      ring
    · refine sum_congr rfl fun j hj ↦ ?_
      have hj' := card_erase_add_one hj
      rw [eval_mul, eval_C, ← ih _ (by omega) ((s.erase i).erase j) rfl, ← hs, ← hj', ← h2]
      ring

end MoreClearRows
