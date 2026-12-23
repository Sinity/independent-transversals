module

public import ClearSets.ManyClear.Law
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The growth of the moments

* `moment_succ_ge`: a lower bound for the mean number of sets of `j + 1` clear rows from that of
  sets of `j`, for all independent rows. The number `c` of clear rows and `c.choose j` are both
  increasing in `c`, so their covariance is not negative.
* `growth_cond`, `growth_univ`: the same for conditioned systems and for systems.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}

omit [Fintype V] in
lemma succ_mul_num (R : Finset I) (j : ℕ) (x : I → V) :
    ((j : ℝ) + 1) * num G R (j + 1) x = ((#(clear G R x) : ℝ) - j) * num G R j x := by
  rw [num, num]
  rcases le_or_gt j #(clear G R x) with h | h
  · have h1 := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq #(clear G R x) j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h1
    push_cast at h1
    linarith
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self j))]

/-- **One more row.** -/
theorem moment_succ_ge (h : Law μ) (R : Finset I) (j : ℕ) :
    (mean μ (fun x ↦ (#(clear G R x) : ℝ)) - j) * moment μ G R j ≤
      (j + 1) * moment μ G R (j + 1) := by
  set D := mean μ fun x ↦ (#(clear G R x) : ℝ) with hD
  have D0 : 0 ≤ D := mean_nonneg h fun _ ↦ Nat.cast_nonneg _
  have key (x : I → V) :
      0 ≤ ((#(clear G R x) : ℝ) - D) * (num G R j x - (⌊D⌋₊.choose j : ℕ)) := by
    rcases le_or_gt #(clear G R x) ⌊D⌋₊ with h1 | h1
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((Nat.cast_le.mpr h1).trans (Nat.floor_le D0)))
        (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.choose_le_choose j h1)))
    · exact mul_nonneg
        (sub_nonneg.mpr ((Nat.lt_floor_add_one D).le.trans (by exact_mod_cast h1)))
        (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.choose_le_choose j h1.le)))
  have h1 := mean_nonneg h key
  have e (x : I → V) : ((#(clear G R x) : ℝ) - D) * (num G R j x - (⌊D⌋₊.choose j : ℕ)) =
      (((j : ℝ) + 1) * num G R (j + 1) x + (j - D) * num G R j x) -
        (⌊D⌋₊.choose j : ℕ) * ((#(clear G R x) : ℝ) - D) := by
    rw [succ_mul_num]
    ring
  simp only [e] at h1
  rw [mean_sub, mean_add, mean_mul_left, mean_mul_left, mean_mul_left, mean_sub, mean_const h,
    ← hD, sub_self, mul_zero, sub_zero] at h1
  rw [moment, moment]
  linarith

omit [Fintype I] in
lemma cond_empty : cond μ ∅ = μ := by
  ext k v
  simp [cond, part]

/-- A row is clear with probability at least `1 / 2`. -/
lemma half_le_prob (h : System μ G) (R : Finset I) (l : I) : 1 / 2 ≤ prob μ G R l := by
  have h1 (u : V) : 1 / 2 ≤ ∏ k ∈ R, (1 - part μ (nbr G (l, u)) k) := by
    have h2 := prod_sub_prod_le (S := R) (a := fun _ ↦ 1)
      (b := fun k ↦ 1 - part μ (nbr G (l, u)) k) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) fun k ↦
        ⟨sub_nonneg.mpr (part_le_one h.law _ k), sub_le_self _ (part_nonneg h.law _ k)⟩
    simp only [prod_const_one, sub_sub_cancel, max_eq_left (part_nonneg h.law _ _)] at h2
    have h3 := (sum_le_sum_of_subset_of_nonneg (subset_univ R) fun k _ _ ↦
      part_nonneg h.law (nbr G (l, u)) k).trans (h.sum_part (l, u))
    linarith
  calc (1 / 2 : ℝ) = ∑ u, μ l u * (1 / 2) := by rw [← sum_mul, h.sum_one, one_mul]
    _ ≤ _ := sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (h1 u) (h.nonneg l u)

lemma prob_le_one (h : System μ G) (R : Finset I) (l : I) : prob μ G R l ≤ 1 := by
  rw [← h.sum_one l]
  exact sum_le_sum fun u _ ↦ mul_le_of_le_one_right (h.nonneg l u) (prod_le_one₀
    (fun k _ ↦ sub_nonneg.mpr (part_le_one h.law _ k)) fun k _ ↦
      sub_le_self _ (part_nonneg h.law _ k))

/-- The mean number of clear rows. -/
lemma mean_card_clear (h : Law μ) (hG : ∀ p q, G.Adj p q → p.1 ≠ q.1) (R : Finset I) :
    mean μ (fun x ↦ (#(clear G R x) : ℝ)) = ∑ l ∈ R, prob μ G R l := by
  have e (x : I → V) : (#(clear G R x) : ℝ) = ∑ l ∈ R, if l ∈ clear G R x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr fun l hl ↦ (mem_clear.mp hl).1]
  simp only [e]
  rw [mean_sum]
  exact sum_congr rfl fun l hl ↦ mean_clear h hG hl

/-- Growth for a conditioned system. -/
theorem growth_cond (h : System μ G) {M : Set (I × V)} (hM : ∑ k, part μ M k ≤ 1 / 2)
    (R : Finset I) (j : ℕ) : (#R - 2 * j - 2) * moment (cond μ M) G R j ≤
      2 * (j + 1) * moment (cond μ M) G R (j + 1) := by
  have hM' (k : I) : part μ M k < 1 := by
    have := (single_le_sum (fun k _ ↦ part_nonneg h.law M k) (mem_univ k)).trans hM
    linarith
  have hC := cond_law h.law hM'
  have h1 := moment_succ_ge (G := G) hC R j
  rw [mean_card_clear hC h.row_ne] at h1
  have h2 := sum_prob_le h hM' (subset_refl R)
  have h3 := card_nsmul_le_sum R _ _ fun l _ ↦ half_le_prob h R l
  rw [nsmul_eq_mul] at h3
  have m0 : 0 ≤ moment (cond μ M) G R j := mean_nonneg hC fun _ ↦ num_nonneg
  have h4 := mul_le_mul_of_nonneg_right
    (show ((#R : ℝ) - 2 * j - 2) / 2 ≤ ∑ l ∈ R, prob (cond μ M) G R l - j by linarith) m0
  linarith

/-- Growth for the system itself. -/
theorem growth_univ (h : System μ G) (j : ℕ) :
    (Fintype.card I / 2 + excess μ G - j) * moment μ G univ j ≤
      (j + 1) * moment μ G univ (j + 1) := by
  have h1 := moment_succ_ge (G := G) h.law univ j
  have h2 : ∑ l, prob μ G univ l = Fintype.card I / 2 + excess μ G := by
    rw [excess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp only [free_eq]
    ring
  rwa [mean_card_clear h.law h.row_ne, h2] at h1

end ClearSets
