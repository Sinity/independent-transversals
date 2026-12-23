module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import DenseLinks.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# Two rows

Let every element of two finite probability spaces be related to mass at least `1/2` on the
other side, and let `α` be the mass of the unrelated pairs. Then some law on the relation has the
given marginals and a density `f ≤ 4` with `E f² ≤ 2` and `E f² ≤ 1 + 4 α`. So its mutual
information is at most `log 2`, and at most `(2 log 2 - 1) + 4 (1 - log 2) α`.

The density is `a i + b j - c` on the relation. The numbers `a` and `b` come from the stationary
law of a Markov chain that moves between the two sides along unrelated pairs.
-/

public section

namespace DenseLinks

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One step of the chain: from `j` go to an unrelated `i` with probability `μ i / s i`, where
`s i` is the mass related to `i`, and otherwise choose `i` by the law `μ`. -/
private theorem exists_step (μ : I → ℝ) (ν : J → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (S : I → J → Prop) [∀ i j, Decidable (S i j)]
    (hrow : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (hcol : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ K : J → I → ℝ, (∀ j i, 0 ≤ K j i) ∧ (∀ j, ∑ i, K j i = 1) ∧
      ∀ p : J → ℝ, (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
        ∃ (c : ℝ) (a : I → ℝ), (∀ i, c ≤ a i) ∧ 0 ≤ c ∧ (∀ i, ∑ j, p j * K j i = μ i * a i) ∧
          ∀ i, (∑ j, if S i j then ν j else 0) * (a i - c) = ∑ j, if S i j then 0 else p j := by
  set s : I → ℝ := fun i ↦ ∑ j, if S i j then ν j else 0 with hs
  have hspos : ∀ i, 0 < s i := fun i ↦ lt_of_lt_of_le (by norm_num) (hrow i)
  set g : J → I → ℝ := fun j i ↦ if S i j then 0 else μ i / s i with hg
  have hg0 : ∀ j i, 0 ≤ g j i := by
    intro j i
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ i) (hspos i).le
  have hg1 : ∀ j, ∑ i, g j i ≤ 1 := by
    intro j
    have h : ∀ i, g j i ≤ 2 * (μ i - if S i j then μ i else 0) := by
      intro i
      simp only [hg]
      split_ifs
      · simp
      · rw [div_le_iff₀ (hspos i)]
        nlinarith [hμ i, hrow i]
    calc ∑ i, g j i ≤ ∑ i, 2 * (μ i - if S i j then μ i else 0) := sum_le_sum fun i _ ↦ h i
      _ = 2 * (1 - ∑ i, if S i j then μ i else 0) := by rw [← mul_sum, sum_sub_distrib, hμ1]
      _ ≤ 1 := by linarith [hcol j]
  refine ⟨fun j i ↦ g j i + (1 - ∑ i', g j i') * μ i, fun j i ↦ ?_, fun j ↦ ?_, ?_⟩
  · exact add_nonneg (hg0 j i) (mul_nonneg (by linarith [hg1 j]) (hμ i))
  · rw [sum_add_distrib, ← mul_sum, hμ1]
    ring
  intro p hp hp1
  set c : ℝ := ∑ j, p j * (1 - ∑ i', g j i') with hc
  have hkey : ∀ i, 0 ≤ (∑ j, if S i j then 0 else p j) / s i := fun i ↦
    div_nonneg (sum_nonneg fun j _ ↦ by split_ifs <;> simp [hp j]) (hspos i).le
  refine ⟨c, fun i ↦ (∑ j, if S i j then 0 else p j) / s i + c, fun i ↦ ?_, ?_, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · linarith [hkey i]
  · exact sum_nonneg fun j _ ↦ mul_nonneg (hp j) (by linarith [hg1 j])
  · have h1 : ∑ j, p j * g j i = μ i * ((∑ j, if S i j then 0 else p j) / s i) := by
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [hg]
      split_ifs
      · simp
      · ring
    calc ∑ j, p j * (g j i + (1 - ∑ i', g j i') * μ i)
        = ∑ j, p j * g j i + c * μ i := by
          rw [hc, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [h1]; ring
  · change s i * _ = _
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (hspos i).ne']

/-- **Two-row theorem.** If every element is related to mass at least `1/2` on the other side,
then some density `f ≤ 4` supported on the relation has all row and column averages `1` and mean
square at most `2`, and at most `1 + 4 α`, where `α` is the mass of the unrelated pairs. -/
theorem exists_density (μ : I → ℝ) (ν : J → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1) (S : I → J → Prop) [∀ i j, Decidable (S i j)]
    (hrow : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (hcol : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧ (∀ i j, f i j ≤ 4) ∧
      ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤ 2 ∧ ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤
        1 + 4 * ∑ i, ∑ j, μ i * ν j * (if S i j then 0 else 1) := by
  have : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hν1
  obtain ⟨K, hK0, hK1, hK⟩ := exists_step μ ν hμ hμ1 S hrow hcol
  obtain ⟨K', hK'0, hK'1, hK'⟩ := exists_step ν μ hν hν1 (fun j i ↦ S i j) hcol hrow
  obtain ⟨p, hp, hp1, hstat⟩ := exists_stationary (fun j j' ↦ ∑ i, K j i * K' i j')
    (fun j j' ↦ sum_nonneg fun i _ ↦ mul_nonneg (hK0 j i) (hK'0 i j'))
    (fun j ↦ by rw [sum_comm]; simp only [← mul_sum, hK'1, mul_one, hK1])
  obtain ⟨c, a, hca, -, hq, ha⟩ := hK p hp hp1
  have hq0 : ∀ i, 0 ≤ μ i * a i := fun i ↦ by
    rw [← hq]
    exact sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hK0 j i)
  have hq1 : ∑ i, μ i * a i = 1 := by
    simp only [← hq]
    rw [sum_comm]
    simp only [← mul_sum, hK1, mul_one, hp1]
  obtain ⟨e, b, heb, he, hr, hb⟩ := hK' (fun i ↦ μ i * a i) hq0 hq1
  have hpb : ∀ j, p j = ν j * b j := by
    intro j
    rw [← hr, ← hstat]
    simp only [← hq, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j' _ ↦ by ring
  have hrowsum : ∀ i, ∑ j, ν j * (if S i j then a i + b j - c else 0) = 1 := by
    intro i
    have h := ha i
    rw [sum_mul] at h
    calc _ = ∑ j, (if S i j then ν j else 0) * (a i - c) + ∑ j, (if S i j then p j else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rw [hpb]; ring
          · ring
      _ = ∑ j, p j := by
          rw [h, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = 1 := hp1
  have hcolsum : ∀ j, ∑ i, μ i * (if S i j then a i + b j - e else 0) = 1 := by
    intro j
    have h := hb j
    rw [sum_mul] at h
    calc _ = ∑ i, (if S i j then μ i else 0) * (b j - e)
            + ∑ i, (if S i j then μ i * a i else 0) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ i, μ i * a i := by
          rw [h, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      _ = 1 := hq1
  have hce : c = e := by
    have h1 : ∑ i, μ i * ∑ j, ν j * (if S i j then a i + b j - c else 0) = 1 := by
      simp only [hrowsum, mul_one, hμ1]
    have h2 : ∑ j, ν j * ∑ i, μ i * (if S i j then a i + b j - e else 0) = 1 := by
      simp only [hcolsum, mul_one, hν1]
    have h3 : ∑ i, μ i * ∑ j, (if S i j then ν j else 0) * (e - c) = 0 := by
      refine Eq.trans ?_ (sub_eq_zero.mpr (h1.trans h2.symm))
      simp only [mul_sum]
      rw [sum_comm (β := ℝ) (s := (univ : Finset J)) (t := (univ : Finset I)), ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    simp only [← sum_mul, ← mul_assoc] at h3
    have h4 : 1 / 2 ≤ ∑ i, μ i * ∑ j, if S i j then ν j else 0 := by
      calc (1 : ℝ) / 2 = ∑ i, μ i * (1 / 2) := by rw [← sum_mul, hμ1, one_mul]
        _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hμ i)
    rcases mul_eq_zero.mp h3 with h | h <;> linarith
  subst hce
  have hf0 : ∀ i j, 0 ≤ if S i j then a i + b j - c else 0 := by
    intro i j
    split_ifs
    · linarith [hca i, heb j]
    · exact le_rfl
  have ha2 : ∀ i, a i ≤ 2 := by
    intro i
    have h : (∑ j, if S i j then ν j else 0) * a i ≤ 1 := by
      rw [← hrowsum i, sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (by linarith [heb j]) (hν j)
      · simp
    nlinarith [hrow i, hca i]
  have hb2 : ∀ j, b j ≤ 2 := by
    intro j
    have h : (∑ i, if S i j then μ i else 0) * b j ≤ 1 := by
      rw [← hcolsum j, sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (by linarith [hca i]) (hμ i)
      · simp
    nlinarith [hcol j, heb j]
  have hmean : ∑ i, ∑ j, μ i * ν j * (if S i j then a i + b j - c else 0) = 1 := by
    simp only [mul_assoc, ← mul_sum, hrowsum, mul_one, hμ1]
  have hplain : ∑ i, ∑ j, μ i * ν j * (a i + b j - c) = 2 - c := by
    have h : ∀ i, ∑ j, μ i * ν j * (a i + b j - c) = μ i * a i + μ i * (1 - c) := by
      intro i
      calc _ = μ i * (a i - c) * ∑ j, ν j + μ i * ∑ j, ν j * b j := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun j _ ↦ by ring
        _ = _ := by simp only [← hpb, hp1, hν1]; ring
    simp only [h, sum_add_distrib, hq1, ← sum_mul, hμ1]
    ring
  have hc4 : 1 - c ≤ 4 * ∑ i, ∑ j, μ i * ν j * (if S i j then 0 else 1) := by
    have h : ∑ i, ∑ j, μ i * ν j * (a i + b j - c) ≤
        ∑ i, ∑ j, (μ i * ν j * (if S i j then a i + b j - c else 0) +
          4 * (μ i * ν j * (if S i j then 0 else 1))) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      have hm := mul_nonneg (hμ i) (hν j)
      split_ifs
      · simp
      · nlinarith [ha2 i, hb2 j]
    simp only [sum_add_distrib, ← mul_sum] at h hmean hplain ⊢
    linarith
  have h1 : ∑ i, ∑ j, μ i * ν j * (if S i j then a i + b j - c else 0) ^ 2 = 2 - c := by
    calc _ = ∑ i, μ i * a i * ∑ j, ν j * (if S i j then a i + b j - c else 0)
        + ∑ j, ν j * b j * ∑ i, μ i * (if S i j then a i + b j - c else 0)
        - c * ∑ i, μ i * ∑ j, ν j * (if S i j then a i + b j - c else 0) := by
          simp only [mul_sum]
          rw [sum_comm (β := ℝ) (s := (univ : Finset J)) (t := (univ : Finset I)),
            ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = 2 - c := by
          simp only [hrowsum, hcolsum, mul_one, hq1, hμ1, ← hpb, hp1]
          ring
  refine ⟨fun i j ↦ if S i j then a i + b j - c else 0, hf0, fun i j h ↦ ?_, hrowsum, hcolsum,
    fun i j ↦ ?_, h1.trans_le (by linarith), h1.trans_le (by linarith)⟩
  · by_contra hS
    simp [hS] at h
  · dsimp only
    split_ifs
    · linarith [ha2 i, hb2 j]
    · norm_num

/-- The mutual information of a density with mean square at most `m`. -/
theorem sum_mul_log_le {μ : I → ℝ} {ν : J → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hμ1 : ∑ i, μ i = 1) {f : I → J → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hrow : ∀ i, ∑ j, ν j * f i j = 1) {m : ℝ} (h2 : ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤ m) :
    ∑ i, ∑ j, μ i * ν j * f i j * Real.log (f i j) ≤ m / 2 + (Real.log 2 - 1) := by
  have key : ∀ x : ℝ, 0 ≤ x → x * Real.log x ≤ x ^ 2 / 2 + (Real.log 2 - 1) * x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · simp
    have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
    rw [Real.log_div hx.ne' two_ne_zero] at h
    nlinarith
  have hmass : ∑ i, ∑ j, μ i * ν j * f i j = 1 := by
    simp only [mul_assoc, ← mul_sum, hrow, mul_one, hμ1]
  calc ∑ i, ∑ j, μ i * ν j * f i j * Real.log (f i j)
      ≤ ∑ i, ∑ j, (μ i * ν j * f i j ^ 2 / 2 + (Real.log 2 - 1) * (μ i * ν j * f i j)) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        have := mul_le_mul_of_nonneg_left (key _ (hf i j)) (mul_nonneg (hμ i) (hν j))
        linarith
    _ = (∑ i, ∑ j, μ i * ν j * f i j ^ 2) / 2 + (Real.log 2 - 1) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, hmass, mul_one]
    _ ≤ _ := by linarith

theorem half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (zero_lt_two' ℝ)
  norm_num at this ⊢
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]

/-- The linear bound for the information, from the two bounds for the mean square. -/
theorem half_add_le {m α : ℝ} (h2 : m ≤ 2) (h4 : m ≤ 1 + 4 * α) :
    m / 2 + (Real.log 2 - 1) ≤ 2 * Real.log 2 - 1 + 4 * (1 - Real.log 2) * α := by
  rcases le_total (1 / 4) α with h | h
  · nlinarith [log_two_le_one]
  · nlinarith [half_le_log_two]

end DenseLinks
