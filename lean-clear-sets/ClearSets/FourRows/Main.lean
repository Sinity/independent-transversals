module

public import ClearSets.FourRows.Bound
import ClearSets.FourRows.Large
import ClearSets.FourRows.Rows4.Slopes0
import ClearSets.FourRows.Rows4.Sum
import ClearSets.FourRows.Rows5.Slopes0
import ClearSets.FourRows.Rows5.Sum
import ClearSets.FourRows.Rows6.Slopes0
import ClearSets.FourRows.Rows6.Sum
import ClearSets.FourRows.Rows7.Slopes0
import ClearSets.FourRows.Rows7.Sum
import ClearSets.FourRows.Rows8.Slopes0
import ClearSets.FourRows.Rows8.Sum
import ClearSets.FourRows.Rows9.Slopes0
import ClearSets.FourRows.Rows9.Sum
import ClearSets.FourRows.Rows10.Slopes0
import ClearSets.FourRows.Rows10.Slopes1
import ClearSets.FourRows.Rows10.Slopes2
import ClearSets.FourRows.Rows10.Slopes3
import ClearSets.FourRows.Rows10.Slopes4
import ClearSets.FourRows.Rows10.Slopes5
import ClearSets.FourRows.Rows10.Slopes6
import ClearSets.FourRows.Rows10.Slopes7
import ClearSets.FourRows.Rows10.Slopes8
import ClearSets.FourRows.Rows10.Slopes9
import ClearSets.FourRows.Rows10.Slopes10
import ClearSets.FourRows.Rows10.Slopes11
import ClearSets.FourRows.Rows10.Slopes12
import ClearSets.FourRows.Rows10.Slopes13
import ClearSets.FourRows.Rows10.Slopes14
import ClearSets.FourRows.Rows10.Slopes15
import ClearSets.FourRows.Rows10.Sum
import ClearSets.FourRows.Rows28.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Four rows without conflict

One label is drawn from each of `n` rows, and `u` is the number of rows whose label has no
conflict. By `le_expect` the mean of `u.choose 4` is at least `n.choose 4 / 16`. There is one
certificate for each `n` from 4 to 9, one for `10 ≤ n ≤ 27` and one for `n ≥ 28`.
-/

@[expose] public section

open Finset

namespace ClearSets.FourRows

/-- The test of the slopes for `10 + m` rows. -/
private lemma Rows10.slopes_valid {m : ℕ} (hm : m < 18) : ∃ q slopes,
    slopesValid (10 + m) (16 * factor) q (phi.base.map (Coeff.at m))
      (phi.stars.map fun A ↦ A.map (Coeff.at m)) slopes = true := by
  interval_cases m
  exacts [⟨_, _, slopes10_valid⟩, ⟨_, _, slopes11_valid⟩, ⟨_, _, slopes12_valid⟩,
    ⟨_, _, slopes13_valid⟩, ⟨_, _, slopes14_valid⟩, ⟨_, _, slopes15_valid⟩,
    ⟨_, _, slopes16_valid⟩, ⟨_, _, slopes17_valid⟩, ⟨_, _, slopes18_valid⟩,
    ⟨_, _, slopes19_valid⟩, ⟨_, _, slopes20_valid⟩, ⟨_, _, slopes21_valid⟩,
    ⟨_, _, slopes22_valid⟩, ⟨_, _, slopesValid_append first23_valid rest23_valid⟩,
    ⟨_, _, slopesValid_append first24_valid rest24_valid⟩,
    ⟨_, _, slopesValid_append first25_valid rest25_valid⟩,
    ⟨_, _, slopesValid_append first26_valid rest26_valid⟩,
    ⟨_, _, slopesValid_append first27_valid rest27_valid⟩]

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {S : System I V}

/-- **Four rows without conflict.** -/
theorem le_expect (half : Half S) :
    ((Fintype.card I).choose 4 : ℝ) / 16 ≤ expect S.prob fun x ↦ ((free S x).choose 4 : ℝ) := by
  rcases Nat.lt_or_ge (Fintype.card I) 4 with h4 | h4
  · rw [Nat.choose_eq_zero_of_lt h4, Nat.cast_zero, zero_div]
    exact sum_nonneg fun x _ ↦
      mul_nonneg (prod_nonneg fun i _ ↦ S.prob_nonneg _ _) (Nat.cast_nonneg _)
  rcases Nat.lt_or_ge (Fintype.card I) 10 with h10 | h10
  · obtain h | h | h | h | h | h : Fintype.card I = 4 ∨ Fintype.card I = 5 ∨ Fintype.card I = 6 ∨
        Fintype.card I = 7 ∨ Fintype.card I = 8 ∨ Fintype.card I = 9 := by omega
    · exact le_expect_of (K := 4) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows4.valid (by decide +kernel) Rows4.low Rows4.checks Rows4.sum
        (value_le (by rw [h]; exact Rows4.slopes4_valid))
    · exact le_expect_of (K := 5) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows5.valid (by decide +kernel) Rows5.low Rows5.checks Rows5.sum
        (value_le (by rw [h]; exact Rows5.slopes5_valid))
    · exact le_expect_of (K := 6) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows6.valid (by decide +kernel) Rows6.low Rows6.checks Rows6.sum
        (value_le (by rw [h]; exact Rows6.slopes6_valid))
    · exact le_expect_of (K := 7) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows7.valid (by decide +kernel) Rows7.low Rows7.checks Rows7.sum
        (value_le (by rw [h]; exact Rows7.slopes7_valid))
    · exact le_expect_of (K := 8) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows8.valid (by decide +kernel) Rows8.low Rows8.checks Rows8.sum
        (value_le (by rw [h]; exact Rows8.slopes8_valid))
    · exact le_expect_of (K := 9) (t := (0 : ℤ)) ⟨by simp [h], rfl, by norm_num⟩ h.ge (by simp)
        half Rows9.valid (by decide +kernel) Rows9.low Rows9.checks Rows9.sum
        (value_le (by rw [h]; exact Rows9.slopes9_valid))
  rcases Nat.lt_or_ge (Fintype.card I) 28 with h28 | h28
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h10
    obtain ⟨q, slopes, hs⟩ := Rows10.slopes_valid (m := m) (by omega)
    exact le_expect_of (K := 8) (t := (m : ℤ)) ⟨by simp [hm], rfl, by norm_num⟩ (by omega)
      (by simp) half Rows10.valid (by decide +kernel) Rows10.low Rows10.checks Rows10.sum
      (value_le (by rw [hm]; exact hs))
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h28
    exact le_expect_of (K := 8) (t := m) ⟨by simp [hm], rfl, by norm_num⟩ (by omega)
      (by simp) half Rows28.valid (by decide +kernel) Rows28.low Rows28.checks Rows28.sum
      (large_le (by simp [hm]) (by omega) _)

end ClearSets.FourRows
