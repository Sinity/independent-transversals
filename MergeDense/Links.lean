module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cut condition for one link

Two rows have masses `μ` and `ν` with sum `2`, and `k i j` is `1` for a conflict and `0` otherwise.
Every label has neighbours of mass at most `1` in the other row. `Cut μ ν k γ φ` says that the
capacities `γ * μ i * ν j` on the pairs without conflict admit a coupling with excess `φ`. This file
proves it for the kinds of links that can be merged.
-/

@[expose] public section

namespace MergeDense.Internal

open Finset

variable {I J : Type*}

/-- For all sets `S` and `T` the capacities on `S × T` are at least `s + t - 2 - φ`. -/
def Cut (μ : I → ℝ) (ν : J → ℝ) (k : I → J → ℝ) (γ φ : ℝ) : Prop :=
  ∀ (S : Finset I) (T : Finset J), ∑ i ∈ S, μ i + ∑ j ∈ T, ν j - 2 ≤
    ∑ i ∈ S, ∑ j ∈ T, γ * (μ i * ν j * (1 - k i j)) + φ

variable [Fintype I] [Fintype J]

/-- Two rows of mass `2` in which every label has neighbours of mass at most `1`. -/
structure IsLink (μ : I → ℝ) (ν : J → ℝ) (k : I → J → ℝ) : Prop where
  left_nonneg : ∀ i, 0 ≤ μ i
  right_nonneg : ∀ j, 0 ≤ ν j
  nonneg : ∀ i j, 0 ≤ k i j
  le_one : ∀ i j, k i j ≤ 1
  left_sum : ∑ i, μ i = 2
  right_sum : ∑ j, ν j = 2
  left_degree : ∀ i, μ i ≠ 0 → ∑ j, ν j * k i j ≤ 1
  right_degree : ∀ j, ν j ≠ 0 → ∑ i, μ i * k i j ≤ 1

/-- The mass of the conflicts between two rows. -/
def conflicts (μ : I → ℝ) (ν : J → ℝ) (k : I → J → ℝ) : ℝ := ∑ i, ∑ j, μ i * ν j * k i j

variable {μ : I → ℝ} {ν : J → ℝ} {k : I → J → ℝ}

theorem IsLink.swap (h : IsLink μ ν k) : IsLink ν μ fun j i ↦ k i j :=
  ⟨h.right_nonneg, h.left_nonneg, fun j i ↦ h.nonneg i j, fun j i ↦ h.le_one i j, h.right_sum,
    h.left_sum, h.right_degree, h.left_degree⟩

theorem conflicts_swap : conflicts ν μ (fun j i ↦ k i j) = conflicts μ ν k := by
  rw [conflicts, conflicts, sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [Fintype I] in
/-- The conflicts of the labels in `S`, if their degrees are at most `x`. -/
private theorem sum_le_mul {x : ℝ} (h0 : ∀ i, 0 ≤ μ i)
    (hx : ∀ i, μ i ≠ 0 → ∑ j, ν j * k i j ≤ x) (S : Finset I) :
    ∑ i ∈ S, ∑ j, μ i * ν j * k i j ≤ x * ∑ i ∈ S, μ i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  rcases eq_or_ne (μ i) 0 with h | h
  · simp [h]
  · linarith [mul_le_mul_of_nonneg_left (hx i h) (h0 i)]

omit [Fintype I] in
/-- The conflicts of the labels in `S`, if their degrees are at least `x`. -/
private theorem mul_le_sum {x : ℝ} (h0 : ∀ i, 0 ≤ μ i)
    (hx : ∀ i, μ i ≠ 0 → x ≤ ∑ j, ν j * k i j) (S : Finset I) :
    x * ∑ i ∈ S, μ i ≤ ∑ i ∈ S, ∑ j, μ i * ν j * k i j := by
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  rcases eq_or_ne (μ i) 0 with h | h
  · simp [h]
  · linarith [mul_le_mul_of_nonneg_left (hx i h) (h0 i)]

namespace IsLink

variable (h : IsLink μ ν k)
include h

theorem term_nonneg (i : I) (j : J) : 0 ≤ μ i * ν j * k i j :=
  mul_nonneg (mul_nonneg (h.left_nonneg i) (h.right_nonneg j)) (h.nonneg i j)

/-- The conflicts between two sets are among those of the first set. -/
private theorem sum_le_left (S : Finset I) (T : Finset J) :
    ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j ≤ ∑ i ∈ S, ∑ j, μ i * ν j * k i j :=
  sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg fun j ↦ h.term_nonneg i j

private theorem sum_le {x y : ℝ} (hx : ∀ i, μ i ≠ 0 → ∑ j, ν j * k i j ≤ x)
    (hy : ∀ j, ν j ≠ 0 → ∑ i, μ i * k i j ≤ y) (S : Finset I) (T : Finset J) :
    ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j ≤ x * ∑ i ∈ S, μ i ∧
      ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j ≤ y * ∑ j ∈ T, ν j := by
  refine ⟨(h.sum_le_left S T).trans (sum_le_mul h.left_nonneg hx S), ?_⟩
  have h1 := (h.swap.sum_le_left T S).trans (sum_le_mul h.right_nonneg hy T)
  rw [sum_comm]
  exact (le_of_eq (sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring)).trans h1

private theorem sum_le_mul_mass (S : Finset I) (T : Finset J) :
    ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j ≤ (∑ i ∈ S, μ i) * ∑ j ∈ T, ν j := by
  rw [sum_mul_sum]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_of_le_one_right
    (mul_nonneg (h.left_nonneg i) (h.right_nonneg j)) (h.le_one i j)

private theorem mass_mem (S : Finset I) : 0 ≤ ∑ i ∈ S, μ i ∧ ∑ i ∈ S, μ i ≤ 2 :=
  ⟨sum_nonneg fun i _ ↦ h.left_nonneg i,
    h.left_sum ▸ sum_le_univ_sum_of_nonneg h.left_nonneg⟩

omit [Fintype I] [Fintype J] h in
/-- The pairs without conflict. -/
private theorem sum_free (γ : ℝ) (S : Finset I) (T : Finset J) :
    ∑ i ∈ S, ∑ j ∈ T, γ * (μ i * ν j * (1 - k i j)) =
      γ * ((∑ i ∈ S, μ i) * ∑ j ∈ T, ν j - ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j) := by
  simp only [← mul_sum, mul_sub, mul_one, sum_sub_distrib]
  rw [sum_mul]

/-- In a dense link the conflicts have mass at least `1`. -/
theorem one_le_conflicts {x y : ℝ} (hxy : 1 ≤ x + y)
    (hx : ∀ i, μ i ≠ 0 → x ≤ ∑ j, ν j * k i j) (hy : ∀ j, ν j ≠ 0 → y ≤ ∑ i, μ i * k i j) :
    1 ≤ conflicts μ ν k := by
  have h1 := mul_le_sum h.left_nonneg hx univ
  have h2 := mul_le_sum h.right_nonneg hy univ
  rw [h.left_sum] at h1
  rw [h.right_sum] at h2
  have h3 := conflicts_swap (μ := μ) (ν := ν) (k := k)
  simp only [conflicts] at h3 ⊢
  linarith

/-- **Any dense link.** The loss is at most `1 / 4` and at most the mass of the conflicts
minus `1`. -/
theorem cut_min (hE : 1 ≤ conflicts μ ν k) :
    Cut μ ν k 1 (min (1 / 4) (conflicts μ ν k - 1)) := by
  intro S T
  obtain ⟨h1, h2⟩ := h.sum_le h.left_degree h.right_degree S T
  have h3 : ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j ≤ conflicts μ ν k :=
    (h.sum_le_left S T).trans
      (sum_le_univ_sum_of_nonneg fun i ↦ sum_nonneg fun j _ ↦ h.term_nonneg i j)
  obtain ⟨hs0, hs2⟩ := h.mass_mem S
  obtain ⟨ht0, ht2⟩ := h.swap.mass_mem T
  rw [sum_free]
  generalize ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j = C at *
  generalize ∑ i ∈ S, μ i = s at *
  generalize ∑ j ∈ T, ν j = t at *
  rw [← sub_le_iff_le_add', le_min_iff]
  rcases le_total s 1 with hs | hs
  · have := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht2)
    constructor <;> nlinarith
  rcases le_total t 1 with ht | ht
  · have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs2)
    constructor <;> nlinarith
  constructor
  · rcases le_total s t with hst | hst
    · nlinarith [sq_nonneg (s - 3 / 2), mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst)]
    · nlinarith [sq_nonneg (t - 3 / 2), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hst)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

/-- **Small degrees.** No loss if all degrees are at most `2 √2 - 2`. -/
theorem cut_of_le (hx : ∀ i, μ i ≠ 0 → ∑ j, ν j * k i j ≤ 2 * √2 - 2)
    (hy : ∀ j, ν j ≠ 0 → ∑ i, μ i * k i j ≤ 2 * √2 - 2) : Cut μ ν k 1 0 := by
  intro S T
  obtain ⟨h1, h2⟩ := h.sum_le h.left_degree h.right_degree S T
  obtain ⟨h3, h4⟩ := h.sum_le hx hy S T
  obtain ⟨hs0, hs2⟩ := h.mass_mem S
  obtain ⟨ht0, ht2⟩ := h.swap.mass_mem T
  rw [sum_free]
  generalize ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j = C at *
  generalize ∑ i ∈ S, μ i = s at *
  generalize ∑ j ∈ T, ν j = t at *
  have hq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rcases le_total s 1 with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht2)]
  rcases le_total t 1 with ht | ht
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs2)]
  rcases le_total s t with hst | hst
  · nlinarith [sq_nonneg (s - √2), mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst)]
  · nlinarith [sq_nonneg (t - √2), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hst)]

/-- **Regular links.** No loss if all degrees are equal. -/
theorem cut_of_eq {x : ℝ} (hx : ∀ i, μ i ≠ 0 → ∑ j, ν j * k i j = x)
    (hy : ∀ j, ν j ≠ 0 → ∑ i, μ i * k i j = x) : Cut μ ν k 1 0 := by
  classical
  intro S T
  have hx1 : x ≤ 1 := by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h.left_sum.trans_ne two_ne_zero)
    exact (hx i hi).symm.trans_le (h.left_degree i hi)
  have h1 := sum_le_mul h.left_nonneg (fun i hi ↦ (hx i hi).le) S
  have h2 := mul_le_sum h.right_nonneg (fun j hj ↦ (hy j hj).ge) Tᶜ
  -- The conflicts of `S` outside `T`.
  have h3 : ∑ i ∈ S, ∑ j, μ i * ν j * k i j = ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j +
      ∑ i ∈ S, ∑ j ∈ Tᶜ, μ i * ν j * k i j := by
    simp only [← sum_add_distrib, sum_add_sum_compl]
  have h4 : ∑ j ∈ Tᶜ, ∑ i, ν j * μ i * k i j = ∑ i ∈ S, ∑ j ∈ Tᶜ, μ i * ν j * k i j +
      ∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, μ i * ν j * k i j := by
    rw [sum_add_sum_compl, sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h5 := h.sum_le_mul_mass Sᶜ Tᶜ
  have h6 := sum_add_sum_compl S μ
  have h7 := sum_add_sum_compl T ν
  rw [h.left_sum] at h6
  rw [h.right_sum] at h7
  obtain ⟨h8, h9⟩ := h.sum_le h.left_degree h.right_degree S T
  obtain ⟨hs0, hs2⟩ := h.mass_mem S
  obtain ⟨ht0, ht2⟩ := h.swap.mass_mem T
  rw [sum_free]
  rw [show ∑ i ∈ Sᶜ, μ i = 2 - ∑ i ∈ S, μ i by linarith,
    show ∑ j ∈ Tᶜ, ν j = 2 - ∑ j ∈ T, ν j by linarith] at h5
  rw [show ∑ j ∈ Tᶜ, ν j = 2 - ∑ j ∈ T, ν j by linarith] at h2
  generalize ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j = C at *
  generalize ∑ i ∈ S, μ i = s at *
  generalize ∑ j ∈ T, ν j = t at *
  rcases le_total (s + t) 2 with hst | hst
  · rcases le_total t 1 with ht | ht
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (show 0 ≤ 1 - s by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hst)]

end IsLink

/-! ### Labels of mass `1 / d` with `d ≤ 3` -/

private theorem quadratic_le_two_rpow {y : ℝ} (h0 : 0 ≤ y) :
    1 + 0.693 * y + 0.24 * y ^ 2 ≤ (2 : ℝ) ^ y := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg (Real.log_nonneg one_le_two) h0)
  rw [← Real.rpow_def_of_pos two_pos] at h1
  have h2 : 0.693 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : (0.693 * y) ^ 2 ≤ (Real.log 2 * y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 h0) 2
  nlinarith [mul_le_mul_of_nonneg_right h2 h0, sq_nonneg y]

/-- The numerical inequality for `d ≤ 3`, for sets of masses `m / d` and `n / d`. -/
private theorem sub_two_le_two_rpow_mul {d m n : ℕ} (hd : 0 < d) (hd3 : d ≤ 3) {s t C E : ℝ}
    (hm : s = m / d) (hn : t = n / d) (hs2 : s ≤ 2) (ht2 : t ≤ 2) (hC1 : C ≤ s) (hC2 : C ≤ t)
    (hC : C ≤ s * t) (hE1 : 1 ≤ E) (hE : (2 - s) * (2 - t) ≤ (4 - s - t) * (E - C)) :
    s + t - 2 ≤ (2 : ℝ) ^ (E - 1) * (s * t - C) := by
  have hpow : 1 ≤ (2 : ℝ) ^ (E - 1) := Real.one_le_rpow one_le_two (by linarith)
  by_cases hf : s + t - 2 ≤ s * t - C
  · linarith [mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hC)]
  push Not at hf
  have hs1 : 1 < s := by
    by_contra! hs1
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht2)]
  have ht1 : 1 < t := by
    by_contra! ht1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hs2)]
  have hs3 : s < 2 := lt_of_le_of_ne hs2 fun h ↦ by rw [h] at hf; linarith
  have ht3 : t < 2 := lt_of_le_of_ne ht2 fun h ↦ by rw [h] at hf; linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hm, lt_div_iff₀ hd', one_mul] at hs1
  rw [hn, lt_div_iff₀ hd', one_mul] at ht1
  rw [hm, div_lt_iff₀ hd'] at hs3
  rw [hn, div_lt_iff₀ hd'] at ht3
  have a1 : d < m := by exact_mod_cast hs1
  have a2 : d < n := by exact_mod_cast ht1
  have a3 : m < 2 * d := by exact_mod_cast hs3
  have a4 : n < 2 * d := by exact_mod_cast ht3
  have key : ∀ {y : ℝ}, 0 ≤ y → y ≤ E - 1 → 0 ≤ s * t - C →
      s + t - 2 ≤ (1 + 0.693 * y + 0.24 * y ^ 2) * (s * t - C) →
      s + t - 2 ≤ (2 : ℝ) ^ (E - 1) * (s * t - C) := fun {y} h0 h1 h2 h3 ↦
    h3.trans (mul_le_mul_of_nonneg_right ((quadratic_le_two_rpow h0).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two h1)) h2)
  interval_cases d
  · omega
  · obtain rfl : m = 3 := by omega
    obtain rfl : n = 3 := by omega
    norm_num at hm hn
    subst hm hn
    exact key (y := C - 3 / 4) (by linarith) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg (show 0 ≤ C - 5 / 4 by linarith) (show 0 ≤ 3 / 2 - C by linarith)])
  · obtain rfl | rfl : m = 4 ∨ m = 5 := by omega
    all_goals obtain rfl | rfl : n = 4 ∨ n = 5 := by omega
    all_goals norm_num at hm hn; subst hm hn
    · have h1 : 0 ≤ C - 10 / 9 := by linarith
      have h2 : 0 ≤ 4 / 3 - C := by linarith
      exact key (y := C - 2 / 3) (by linarith) (by linarith) (by linarith)
        (by nlinarith [mul_nonneg h1 h2, mul_nonneg h1 (mul_nonneg h1 h2)])
    · have h1 : 0 ≤ C - 11 / 9 := by linarith
      have h2 : 0 ≤ 4 / 3 - C := by linarith
      exact key (y := C - 7 / 9) (by linarith) (by linarith) (by linarith)
        (by nlinarith [mul_nonneg h1 h2, mul_nonneg h1 (mul_nonneg h1 h2)])
    · have h1 : 0 ≤ C - 11 / 9 := by linarith
      have h2 : 0 ≤ 4 / 3 - C := by linarith
      exact key (y := C - 7 / 9) (by linarith) (by linarith) (by linarith)
        (by nlinarith [mul_nonneg h1 h2, mul_nonneg h1 (mul_nonneg h1 h2)])
    · have h1 : 0 ≤ C - 13 / 9 := by linarith
      have h2 : 0 ≤ 5 / 3 - C := by linarith
      exact key (y := C - 5 / 6) (by linarith) (by linarith) (by linarith)
        (by nlinarith [mul_nonneg h1 h2, mul_nonneg h1 (mul_nonneg h1 h2)])

omit [Fintype I] in
private theorem exists_sum_eq {d : ℕ} (hμ : ∀ i, μ i = 0 ∨ μ i = 1 / d) (S : Finset I) :
    ∃ m : ℕ, ∑ i ∈ S, μ i = m / d := by
  classical
  refine ⟨#{i ∈ S | μ i ≠ 0}, ?_⟩
  rw [← sum_filter_ne_zero, sum_congr rfl fun i hi ↦ (hμ i).resolve_left (mem_filter.mp hi).2,
    sum_const, nsmul_eq_mul, mul_one_div]

/-- **At most six labels in a row.** If all labels have mass `1 / d` with `d ≤ 3`, a dense link has
a coupling with density at most `2 ^ (E - 1)`, where `E` is the mass of the conflicts. -/
theorem IsLink.cut_two_rpow (h : IsLink μ ν k) {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    (hμ : ∀ i, μ i = 0 ∨ μ i = 1 / d) (hν : ∀ j, ν j = 0 ∨ ν j = 1 / d) {x y : ℝ}
    (hxy : 1 ≤ x + y) (hx : ∀ i, μ i ≠ 0 → x ≤ ∑ j, ν j * k i j)
    (hy : ∀ j, ν j ≠ 0 → y ≤ ∑ i, μ i * k i j) :
    Cut μ ν k ((2 : ℝ) ^ (conflicts μ ν k - 1)) 0 := by
  classical
  intro S T
  obtain ⟨m, hm⟩ := exists_sum_eq hμ S
  obtain ⟨n, hn⟩ := exists_sum_eq hν T
  obtain ⟨h1, h2⟩ := h.sum_le h.left_degree h.right_degree S T
  have h3 := mul_le_sum h.left_nonneg hx Sᶜ
  have h4 := mul_le_sum h.right_nonneg hy Tᶜ
  have h5 : ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j + ∑ i ∈ Sᶜ, ∑ j, μ i * ν j * k i j ≤
      conflicts μ ν k := by
    rw [conflicts, ← sum_add_sum_compl S]
    exact add_le_add (h.sum_le_left S T) le_rfl
  have h6 : ∑ i ∈ S, ∑ j ∈ T, μ i * ν j * k i j + ∑ j ∈ Tᶜ, ∑ i, ν j * μ i * k i j ≤
      conflicts μ ν k := by
    rw [← conflicts_swap, conflicts, ← sum_add_sum_compl T]
    refine add_le_add ?_ le_rfl
    rw [sum_comm]
    refine (le_of_eq ?_).trans (h.swap.sum_le_left T S)
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  have h7 := sum_add_sum_compl S μ
  have h8 := sum_add_sum_compl T ν
  rw [h.left_sum] at h7
  rw [h.right_sum] at h8
  rw [show ∑ i ∈ Sᶜ, μ i = 2 - ∑ i ∈ S, μ i by linarith] at h3
  rw [show ∑ j ∈ Tᶜ, ν j = 2 - ∑ j ∈ T, ν j by linarith] at h4
  have hs2 := (h.mass_mem S).2
  have ht2 := (h.swap.mass_mem T).2
  rw [sum_free, add_zero]
  refine sub_two_le_two_rpow_mul hd hd3 hm hn hs2 ht2 (by linarith) (by linarith)
    (h.sum_le_mul_mass S T) (h.one_le_conflicts hxy hx hy) ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht2),
    mul_le_mul_of_nonneg_left (h3.trans (le_sub_iff_add_le'.mpr h5)) (sub_nonneg.mpr ht2),
    mul_le_mul_of_nonneg_left (h4.trans (le_sub_iff_add_le'.mpr h6)) (sub_nonneg.mpr hs2)]

end MergeDense.Internal
