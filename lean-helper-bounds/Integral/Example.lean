import Integral.Rows
import Mathlib.Algebra.BigOperators.Fin

/-! The hypotheses are consistent: one row with two labels of mass one and no conflict. -/
namespace Integral
open Finset

noncomputable def one : Rows Unit (Fin 2) where
  row _ := ()
  μ _ := 1
  B _ := ∅
  r _ := 2/3
  V _ := 1

theorem one_helped : one.Helped 1 where
  mass_nonneg _ := zero_le_one
  mass_two _ := by norm_num [one, sum_filter]
  load _ := by simp [one]
  mean _ := by norm_num [one, sum_filter]
  nonneg _ := by norm_num [one]
  floor _ := by norm_num [one]
  free _ _ := le_rfl
  single _ k h := absurd h.symm (singleton_nonempty k |>.ne_empty)
  double u j k _ h := by
    have := congrArg card h
    simp [one] at this

end Integral
