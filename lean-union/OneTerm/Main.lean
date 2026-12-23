module

public import OneTerm.Classes
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import OneTerm.Few
import OneTerm.Many
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-term inequality fails

The examples as matrices of weights, for `n ≥ 13` with any factor `κ ≥ 0`, and for `n ≥ 10` with the
factor `n ^ 3 (h - 1) n! / n ^ n`, where `h` is the `n`-th harmonic number.
-/

public section

namespace OneTerm

open Finset

open scoped Classical in
/-- The matrix `t` of weights violates the inequality with the factor `κ`. -/
@[expose] def Violates {n : ℕ} {ι : Type} [Fintype ι] (κ : ℝ) (t : Fin n → ι → ℝ) : Prop :=
  (∀ i c, 0 ≤ t i c) ∧ (∀ i, ∑ c, t i c = 1) ∧
    ∑ x : Fin n → ι with Function.Injective x, ∏ i, t i (x i) <
      n.factorial / n ^ n + κ * ((∑ c, ((∑ i, t i c ^ 2) * (∑ i, t i c) - ∑ i, t i c ^ 3) *
        (1 - ∑ i, t i c)) / (n * (n - 1)))

theorem exists_violates {n : ℕ} (hn : 13 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (ι : Type) (_ : Fintype ι) (t : Fin n → ι → ℝ), Violates κ t := by
  refine ⟨_, inferInstance, Many.weight n, Many.weight_nonneg, Many.sum_weight, ?_⟩
  refine (sum_eq_zero fun x hx ↦ ?_).trans_lt ?_
  · exact Many.prob_eq_zero hn x ((@mem_filter _ _ (_) _ _).mp hx).2
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by lia : 1 ≤ n)
  have h2 : (0 : ℝ) < n.factorial / n ^ n := by positivity
  exact add_pos_of_pos_of_nonneg h2 (mul_nonneg hκ (div_nonneg (Many.term_nonneg hn)
    (mul_nonneg (by linarith) (by linarith))))

private theorem exists_violates_few {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) :
    ∃ (ι : Type) (_ : Fintype ι) (t : Fin (9 + e) → ι → ℝ), Violates
      ((9 + e : ℕ) ^ 3 * (harmonic (9 + e) - 1) * (9 + e).factorial / (9 + e : ℕ) ^ (9 + e)) t := by
  classical
  refine ⟨_, inferInstance, fun i c ↦ ((Few.weight e i c / 360 : ℚ) : ℝ), fun i c ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · exact Rat.cast_nonneg.mpr (div_nonneg (Few.weight_nonneg e i c) (by norm_num))
  · have h : ∑ c, Few.weight e i c / 360 = 1 := by
      rw [← sum_div, Few.sum_weight h1 h3, div_self (by norm_num)]
    refine (Rat.cast_sum univ fun c ↦ Few.weight e i c / 360).symm.trans ?_
    rw [h, Rat.cast_one]
  · have h := Few.fails h1 h3
    unfold Few.Fails at h
    have hp := div_le_div_of_nonneg_right (Few.sum_injective_le e)
      (by positivity : (0 : ℚ) ≤ 360 ^ (9 + e))
    have hd : ∀ x : Fin (9 + e) → Fin (9 + e), (∏ i, Few.weight e i (x i)) / 360 ^ (9 + e) =
        ∏ i, Few.weight e i (x i) / 360 := fun x ↦ by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [sum_div] at hp
    simp only [hd] at hp
    have hh : ∑ i ∈ range (9 + e), (1 / (i + 1) : ℚ) = harmonic (9 + e) :=
      sum_congr rfl fun i _ ↦ by rw [one_div]; push_cast; rfl
    rw [hh] at h
    have h' := (Rat.cast_lt (K := ℝ)).mpr (hp.trans_lt h)
    push_cast at h' ⊢
    convert h'

/-- The factor that a proof with at most `n + 1` labels in every term needs. -/
theorem exists_violates_harmonic {n : ℕ} (hn : 10 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (t : Fin n → ι → ℝ), Violates
      (n ^ 3 * (harmonic n - 1) * n.factorial / n ^ n) t := by
  rcases le_or_gt 13 n with h | h
  · refine exists_violates h ?_
    have h1 : (1 : ℚ) ≤ harmonic n := by
      have h2 := single_le_sum (f := fun i : ℕ ↦ ((i + 1 : ℕ) : ℚ)⁻¹) (s := range n)
        (fun i _ ↦ by positivity) (mem_range.mpr (by lia : 0 < n))
      simpa [harmonic] using h2
    have h2 : (0 : ℝ) ≤ harmonic n - 1 := sub_nonneg.mpr (by exact_mod_cast h1)
    positivity
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (by lia : 9 ≤ n)
    exact exists_violates_few (by lia) (by lia)

end OneTerm
