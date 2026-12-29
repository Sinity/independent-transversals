import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging the quadratic term and covariance together

The smaller of the two one-row ratios bounds the deletion of both
rows. Its deficit from M then bounds the difference of the ratios.
The proof of the padding step follows Weight.close.
-/

open Finset
namespace Weight.Pair
noncomputable section

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u T D : ι → ℝ}
  {M U r γ g K q : ℝ}

/-- Weight on ordered distinct pairs. -/
def joint (s : Finset ι) (u : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j * F i j

theorem swap (F : ι → ι → ℝ) :
    joint s u F = joint s u (fun i j => F j i) := by
  rw [joint, joint, sum_comm' (t' := s) (s' := fun i => s.erase i)
    (by intro i j; simp only [mem_erase]; tauto)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Even with the diagonal excluded, the pairwise minimum costs at
most the mean with the missing mass placed at M. -/
theorem mean_min (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (ht : ∀ i ∈ s, T i ≤ M) :
    joint s u (fun i j => min (T i) (T j)) ≤
      (∑ i ∈ s, u i * ∑ j ∈ s.erase i, u j) *
        (∑ i ∈ s, u i * T i + (1 - ∑ i ∈ s, u i)*M) := by
  rw [joint, sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp only [mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hu i hi)
  let a := ∑ j ∈ s.erase i, u j
  let b := 1 - ∑ j ∈ s, u j
  have ha : 0 ≤ a := sum_nonneg fun j hj => hu j (mem_of_mem_erase hj)
  have hb : 0 ≤ b := sub_nonneg.mpr hm
  have he : a + u i + b = 1 := by rw [show a + u i = ∑ j ∈ s, u j from sum_erase_add _ _ hi]; unfold b; ring
  calc
    _ ≤ ∑ j ∈ s.erase i, (a * (u j * T j) + u j * (u i * T i + b*M)) := by
      refine sum_le_sum fun j hj => ?_
      have h := hu j (mem_of_mem_erase hj)
      have p := mul_le_mul_of_nonneg_left (min_le_right (T i) (T j)) ha
      have l := mul_le_mul_of_nonneg_left (min_le_left (T i) (T j)) (hu i hi)
      have w := mul_le_mul_of_nonneg_left ((min_le_left (T i) (T j)).trans (ht i hi)) hb
      have : min (T i) (T j) ≤ a * T j + (u i*T i + b*M) := by
        linarith only [p, l, w, congrArg (· * min (T i) (T j)) he]
      exact (mul_le_mul_of_nonneg_left this h).trans_eq (by ring)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul,
        ← sum_erase_add s (fun j => u j * T j) hi]
      change a * _ + a * _ = a * (_ + b*M)
      ring

/-- Endpoint conditions suffice even when U = M. -/
theorem price {t : ℝ} (hl : U ≤ t) (hh : t ≤ M)
    (hu : K*M*U/2 + r*γ*((M-U)*g) ≤ q*(1+r*U))
    (hm : K*M^2/2 ≤ q*(1+r*M)) :
    K*M*t/2 + r*γ*((M-t)*g) ≤ q*(1+r*t) := by
  rcases hl.eq_or_lt with h | h
  · rwa [← h]
  refine le_of_mul_le_mul_left (a := M-U) ?_ (by linarith)
  linear_combination (M-t)*hu + (t-U)*hm

theorem charge (hr : 0 < r) (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (ht : ∀ i ∈ s, U ≤ T i ∧ T i ≤ M)
    (hD : ∀ i ∈ s, 0 ≤ D i ∧ D i ≤ 2*g)
    (hu' : K*M*U/2 + r*γ*((M-U)*g) ≤ q*(1+r*U))
    (hm' : K*M^2/2 ≤ q*(1+r*M)) :
    K*M/2 * joint s u (fun i j => min (T i) (T j)) +
      r*γ * (∑ i ∈ s, u i * (D i * ∑ j ∈ s, u j * (T i - T j))) ≤
      q*(∑ i ∈ s, u i * ∑ j ∈ s.erase i, u j) *
        (1 + r*(∑ i ∈ s, u i*T i + (1 - ∑ i ∈ s, u i)*M)) := by
  let F (i j : ι) := D i * (T i - T j)
  let L (i j : ι) := min (T i) (T j)
  let S := ∑ i ∈ s, u i * ∑ j ∈ s.erase i, u j
  have hF : (∑ i ∈ s, u i * (D i * ∑ j ∈ s, u j * (T i - T j))) = joint s u F := by
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase s (fun j => u j * (T i - T j)) hi, sub_self, mul_zero, zero_add,
      mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by unfold F; ring
  have bound (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      K*M*L i j + r*γ*(F i j + F j i) ≤ 2*q + 2*q*r*L i j := by
    have h := price (le_min (ht i hi).1 (ht j hj).1)
      ((min_le_left _ _).trans (ht i hi).2) hu' hm'
    have h1 : F i j + F j i ≤ 2*((M-L i j)*g) := by
      unfold L F
      rcases le_total (T i) (T j) with a | a
      · rw [min_eq_left a]
        have := mul_le_mul (hD j hj).2 (show T j - T i ≤ M - T i by linarith [(ht j hj).2])
          (sub_nonneg.mpr a) ((hD j hj).1.trans (hD j hj).2)
        linarith only [this, mul_nonpos_of_nonneg_of_nonpos (hD i hi).1 (sub_nonpos.mpr a)]
      · rw [min_eq_right a]
        have := mul_le_mul (hD i hi).2 (show T i - T j ≤ M - T j by linarith [(ht i hi).2])
          (sub_nonneg.mpr a) ((hD i hi).1.trans (hD i hi).2)
        linarith only [this, mul_nonpos_of_nonneg_of_nonpos (hD j hj).1 (sub_nonpos.mpr a)]
    unfold L at *
    linarith only [h, mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.le hγ)]
  have sum : K*M * joint s u L + r*γ*(joint s u F + joint s u F) ≤
      2*q*S + 2*q*r*joint s u L := by
    nth_rw 2 [swap (s := s) (u := u) F]
    unfold joint S
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hj' := mem_of_mem_erase hj
    linarith only [mul_le_mul_of_nonneg_left (bound i j hi hj')
      (mul_nonneg (hu i hi) (hu j hj'))]
  have low := mean_min hu hm (fun i hi => (ht i hi).2)
  rw [hF]
  unfold L S at sum
  linarith only [sum, mul_le_mul_of_nonneg_left low (mul_nonneg hq hr.le)]

/-- Padding, propagation and joint price in a single step. -/
theorem close {u t D : ι → ℝ} {r M U h g γ κ Q x K q : ℝ} (hr : 0 < r) (hU : 0 < U) (hUM : U ≤ M)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (ht : ∀ i ∈ s, t i ≤ M)
    (hD : ∀ i ∈ s, 0 ≤ D i ∧ D i ≤ 2*g) (hh : 0 ≤ h) (hx : x ≤ h) (hκ : h*(r*M) ≤ κ)
    (hγ : r*M ≤ γ*(1+r*M)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hq : 0 ≤ q)
    (hu' : K*M*U/2 + r*γ*((M-U)*g) ≤ q*(1+r*U))
    (hm' : K*M^2/2 ≤ q*(1+r*M))
    (hQ : Q ≤ K*M/2 * joint s u (fun i j => min (max (t i) U) (max (t j) U)))
    (main : x * (1 + r * ∑ i ∈ s, u i * t i) ≤ -κ * (1 - ∑ i ∈ s, u i) + Q +
      r * ∑ i ∈ s, u i * (D i * t i) - κ * ∑ i ∈ s, u i * max (1 - t i / U) 0) :
    x ≤ γ * ∑ i ∈ s, u i * D i + q * ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k := by
  have hM : 0 < M := hU.trans_le hUM
  set σ := ∑ i ∈ s, u i with hσ
  set T : ι → ℝ := fun i => max (t i) U with hTd
  have hT (i) (hi : i ∈ s) : U ≤ T i ∧ T i ≤ M := ⟨le_max_right _ _, max_le (ht i hi) hUM⟩
  set Λ := 1 + r * (∑ i ∈ s, u i * T i + (1-σ)*M) with hΛ
  have hrU : 0 < 1 + r*U := by positivity
  have hTs : ∑ i ∈ s, u i * T i = ∑ i ∈ s, u i * t i + U * ∑ i ∈ s, u i * max (1 - t i/U) 0 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : T i = t i + U * max (1 - t i/U) 0 := by
      simp only [hTd]
      rw [mul_max_of_nonneg _ _ hU.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hU.ne']
      rcases le_total (t i) U with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [this]; ring
  have hJ : 0 ≤ ∑ i ∈ s, u i * max (1 - t i/U) 0 :=
    sum_nonneg fun i hi => mul_nonneg (hu i hi) (le_max_right _ _)
  have hκU : h*(r*U) ≤ κ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUM hr.le) hh).trans hκ
  -- the inequality with the larger numbers
  have m1 : x * Λ ≤ Q + r * ∑ i ∈ s, u i * (D i * T i) := by
    have a1 : x * (r*(1-σ)*M) ≤ κ*(1-σ) := by
      have := mul_le_mul_of_nonneg_right hκ (sub_nonneg.mpr hm)
      have b := mul_le_mul_of_nonneg_right hx (mul_nonneg (mul_nonneg hr.le hM.le) (sub_nonneg.mpr hm))
      linarith
    have a2 : x * (r*(U * ∑ i ∈ s, u i * max (1 - t i/U) 0)) ≤ κ * ∑ i ∈ s, u i * max (1 - t i/U) 0 := by
      have := mul_le_mul_of_nonneg_right hκU hJ
      have b := mul_le_mul_of_nonneg_right hx (mul_nonneg (mul_nonneg hr.le hU.le) hJ)
      linarith
    have a3 : r * ∑ i ∈ s, u i * (D i * t i) ≤ r * ∑ i ∈ s, u i * (D i * T i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (hD i hi).1) (hu i hi)) hr.le
    rw [hΛ, hTs]
    linarith
  have m2 : 1 + r*U ≤ Λ := by
    have : σ*U ≤ ∑ i ∈ s, u i * T i := by
      rw [hσ, sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hT i hi).1 (hu i hi)
    have b := mul_le_mul_of_nonneg_left hUM (sub_nonneg.mpr hm)
    have := mul_le_mul_of_nonneg_left (show U ≤ ∑ i ∈ s, u i * T i + (1-σ)*M by linarith) hr.le
    linarith
  have m3 : r * ∑ i ∈ s, u i * (D i * T i) - γ * Λ * ∑ i ∈ s, u i * D i ≤
      r*γ * ∑ i ∈ s, u i * (D i * ∑ k ∈ s, u k * (T i - T k)) := by
    have e : r * ∑ i ∈ s, u i * (D i * T i) - γ * Λ * ∑ i ∈ s, u i * D i =
        r*γ * ∑ i ∈ s, u i * (D i * ∑ k ∈ s, u k * (T i - T k)) +
        ∑ i ∈ s, u i * (D i * (r * T i * (1-γ*σ) - γ - γ*(r*((1-σ)*M)))) := by
      have : ∀ i, ∑ k ∈ s, u k * (T i - T k) = σ * T i - ∑ k ∈ s, u k * T k := fun i => by
        rw [hσ, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
      simp only [this]
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hΛ]; ring
    have neg : ∑ i ∈ s, u i * (D i * (r * T i * (1-γ*σ) - γ - γ*(r*((1-σ)*M)))) ≤ 0 := by
      refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hu i hi)
        (mul_nonpos_of_nonneg_of_nonpos (hD i hi).1 ?_)
      have hγσ : 0 ≤ 1 - γ*σ := by nlinarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT i hi).2 hr.le) hγσ
      linarith
    linarith only [e, neg]
  have z := charge hr hγ0 hq hu hm hT hD hu' hm'
  change K*M/2 * joint s u (fun i j => min (T i) (T j)) + _ ≤
    q*(∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k) * Λ at z
  change Q ≤ K*M/2 * joint s u (fun i j => min (T i) (T j)) at hQ
  refine le_of_mul_le_mul_right (a := Λ) ?_ (hrU.trans_le m2)
  linarith only [m1, m3, z, hQ]

end
end Weight.Pair
