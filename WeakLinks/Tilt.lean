module

public import ProductLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments and Lemma A

A sum of functions of single coordinates is large with small probability, by the usual exponential
moment. The product of the exponentials expands into nonnegative functions of few coordinates, so
the bound can be used in the hypothesis of Lemma A.
-/

public section

namespace ProductLaw

open Finset hiding expect
open Real

variable {I : Type} [Fintype I] [DecidableEq I] {α : I → Type*} [∀ c, Fintype (α c)]

/-- On the event `P`, the sum of the `n c (x c)` over `S \ J₀` is large, up to a factor `h` that
depends on the coordinates in `J₀`. The cost is the exponential moment with parameter `l`. -/
theorem Covers.of_tilt {w : ∀ c, α c → ℝ} (hw : IsLaws w) {τ : ℝ} {S J₀ : Finset I} {i : I}
    (hi : i ∈ J₀) (hJ : J₀ ⊆ S) {P : (∀ c, α c) → Prop} {h : (∀ c, α c) → ℝ}
    (h0 : ∀ x, 0 ≤ h x) (hdep : DependsOn' h J₀) {n : ∀ c, α c → ℝ} {l k T μ : ℝ} (hl : 0 ≤ l)
    (hn : ∀ c a, 0 ≤ n c a) (hk : ∀ c a, n c a ≤ k)
    (hμ : ∑ c ∈ S \ J₀, ∑ a, w c a * n c a ≤ μ)
    (hP : ∀ x, P x → 1 ≤ h x * exp (l * (∑ c ∈ S \ J₀, n c (x c) - T))) :
    Covers w τ S i P (exp (τ * #J₀) * expect w h * exp (exp (τ + l * k) * l * μ - l * T)) := by
  let g (c : I) (a : α c) : ℝ := exp (l * n c a) - 1
  have hg : ∀ c a, 0 ≤ g c a := fun c a ↦
    sub_nonneg.mpr (one_le_exp (mul_nonneg hl (hn c a)))
  -- the mean of one factor
  have mean_le : ∀ c, ∑ a, w c a * g c a ≤ l * exp (l * k) * ∑ a, w c a * n c a := fun c ↦ by
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(l * n c a))) (exp_pos (l * n c a)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hk c a) hl)) (mul_nonneg hl (hn c a))
    have h3 : g c a ≤ l * n c a * exp (l * k) := by
      simp only [g]
      linarith
    exact (mul_le_mul_of_nonneg_left h3 (hw.nonneg c a)).trans_eq (by ring)
  have expect_eq : ∀ R ⊆ S \ J₀, exp (τ * #(J₀ ∪ R)) *
      expect w (fun x ↦ h x * exp (-(l * T)) * ∏ c ∈ R, g c (x c)) =
      exp (τ * #J₀) * expect w h * exp (-(l * T)) *
        ∏ c ∈ R, exp τ * ∑ a, w c a * g c a := fun R hR ↦ by
    have disj : Disjoint J₀ R := disjoint_of_subset_right hR disjoint_sdiff
    have h1 := expect_mul hw (f := fun x ↦ h x * exp (-(l * T))) (g := fun x ↦ ∏ c ∈ R, g c (x c))
      (fun x y hx ↦ by simp only [hdep x y hx])
      (fun x y hx ↦ prod_congr rfl fun c hc ↦ by rw [hx c hc]) disj
    have h2 := expect_prod hw R (fun c ↦ {c})
      (fun c _ c' _ hne ↦ disjoint_singleton.mpr hne) (fun c x ↦ g c (x c))
      (fun c _ x y hx ↦ by simp only [hx c (mem_singleton_self c)])
    have h3 : expect w (fun x ↦ h x * exp (-(l * T))) = exp (-(l * T)) * expect w h := by
      rw [← expect_const_mul]
      simp only [mul_comm]
    rw [h1, h2, h3, card_union_of_disjoint disj, Nat.cast_add, mul_add, exp_add,
      prod_mul_distrib, prod_const, ← exp_natCast_mul, mul_comm (#R : ℝ) τ]
    simp only [expect_apply hw _ (g _)]
    ring
  refine ⟨Finset I, (S \ J₀).powerset, fun R ↦ J₀ ∪ R,
    fun R x ↦ h x * exp (-(l * T)) * ∏ c ∈ R, g c (x c), fun R hR ↦ ⟨mem_union_left _ hi,
      union_subset hJ ((mem_powerset.mp hR).trans sdiff_subset), fun x y hx ↦ ?_, fun x ↦ ?_⟩,
    fun x hx ↦ ?_, ?_⟩
  · dsimp only
    rw [hdep x y fun c hc ↦ hx c (mem_union_left _ hc),
      prod_congr rfl fun c hc ↦ by rw [hx c (mem_union_right _ hc)]]
  · exact mul_nonneg (mul_nonneg (h0 x) (exp_pos _).le) (prod_nonneg fun c _ ↦ hg c _)
  · refine (hP x hx).trans_eq ?_
    rw [← mul_sum, ← prod_one_add]
    simp only [g, add_sub_cancel]
    rw [← exp_sum, mul_assoc, ← exp_add, ← mul_sum]
    congr 2
    ring
  · rw [sum_congr rfl fun R hR ↦ expect_eq R (mem_powerset.mp hR), ← mul_sum, ← prod_one_add,
      sub_eq_neg_add, exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (exp_pos _).le (expect_nonneg hw h0)) (exp_pos _).le)
    have h1 : ∀ c, 0 ≤ ∑ a, w c a * g c a := fun c ↦
      sum_nonneg fun a _ ↦ mul_nonneg (hw.nonneg c a) (hg c a)
    refine (prod_le_prod₀ (fun c _ ↦ by have := h1 c; positivity) fun c _ ↦
      (add_comm _ _).trans_le (add_one_le_exp _)).trans ?_
    rw [← exp_sum, ← mul_sum]
    refine exp_le_exp.mpr ?_
    calc exp τ * ∑ c ∈ S \ J₀, ∑ a, w c a * g c a
        ≤ exp τ * (l * exp (l * k) * μ) := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum fun c _ ↦ mean_le c).trans ?_)
            (exp_pos τ).le
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hμ (by positivity)
      _ = exp (τ + l * k) * l * μ := by
          rw [exp_add]
          ring

end ProductLaw
