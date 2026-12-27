import Activity.Sign
import Activity.Coeff

/-!
# The polynomial step without normalized-coefficient hypotheses

The premises are only: nonnegative masses of sum at most one, positive subset weights, and the
one-row deletion estimate `W (insert i A) ≤ rate r * W A`.
-/

open Finset NTSign NTCoeff
namespace Neutral

variable {ι : Type*} [DecidableEq ι]

/-- The partition sum when the vacancy of every `i` is increased by `t * u i`. -/
noncomputable def poly (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (t : ℝ) : ℝ :=
  ∑ B ∈ s.powerset, (∏ i ∈ B, t * u i) * W B

/-- The normalized coefficients. -/
noncomputable def D (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (r : ℝ) (j : ℕ) : ℝ :=
  coeff s u W j * j.factorial / rate r ^ j

omit [DecidableEq ι] in
theorem coeff_of_card_lt (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) {j : ℕ} (h : #s < j) :
    coeff s u W j = 0 := by
  rw [coeff, powersetCard_eq_empty.mpr h, sum_empty]

omit [DecidableEq ι] in
theorem poly_eq (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (t : ℝ) :
    poly s u W t = ∑ j ∈ range (#s + 3), coeff s u W j * t^j := by
  have e : ∑ j ∈ range (#s + 3), coeff s u W j * t^j =
      ∑ j ∈ range (#s + 1), coeff s u W j * t^j := by
    refine (sum_subset (range_mono (by omega)) fun j _ hj => ?_).symm
    rw [coeff_of_card_lt s u W (by simpa using hj), zero_mul]
  rw [e, poly, sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff, sum_mul]
  refine sum_congr rfl fun B hB => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hB).2]
  ring

omit [DecidableEq ι] in
/-- The exact expansion about the neutral weight. -/
theorem poly_sub (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) {r : ℝ} (hr : 0 < r) :
    poly s u W (1 - 1/(1+r)) - (1+r) * poly s u W (-(1/(1+r))) =
      r * (D s u W r 1 - D s u W r 0) +
        ∑ j ∈ Icc 2 (#s + 2), fac r j * bracket r j * D s u W r j := by
  have hL := rate_pos hr
  have hv : (1+r) ≠ 0 := by positivity
  have h2 : (1+2*r) ≠ 0 := by positivity
  have e1 : rate r * (1 - 1/(1+r)) = x r * r := by
    unfold rate x; field_simp; ring
  have e0 : rate r * (-(1/(1+r))) = x r * (-1) := by
    unfold rate x; field_simp
  have hj (j : ℕ) : coeff s u W j * (1 - 1/(1+r))^j - (1+r) * (coeff s u W j * (-(1/(1+r)))^j)
      = fac r j * bracket r j * D s u W r j := by
    have p1 := congrArg (· ^ j) e1
    have p0 := congrArg (· ^ j) e0
    simp only [mul_pow] at p1 p0
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    unfold fac bracket D
    rw [← mul_div_assoc, eq_div_iff (pow_pos hL j).ne']
    have hc : x r ^ j / (j.factorial : ℝ) * (r^j - (1+r)*(-1)^j) *
        (coeff s u W j * j.factorial) =
        coeff s u W j * (x r ^ j * r^j - (1+r) * (x r ^ j * (-1)^j)) := by
      field_simp
    rw [hc]
    linear_combination coeff s u W j * p1 - (1+r) * coeff s u W j * p0
  rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib, sum_congr rfl fun j _ => hj j,
    ← sum_range_add_sum_Ico _ (show 2 ≤ #s + 3 by omega)]
  congr 1
  simp only [sum_range_succ, sum_range_zero, fac, bracket, x]
  norm_num
  field_simp
  ring

variable {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {r : ℝ}

/-- The tail is negative by a definite amount, except when it has no quadratic part. -/
theorem tail_neg (hr : 0 < r) (hL : rate r ≤ Real.log (1+r)) {d : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ j, 2 ≤ j → j < n → d (j+1) ≤ d j) (h0 : 0 ≤ d n) :
    ∃ ε > 0, ∑ j ∈ Icc 2 n, fac r j * bracket r j * d j ≤ -(ε * d 2) := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc 2 n)
    (fun k => ∑ j ∈ Icc 2 k, fac r j * bracket r j) ⟨2, by simp [hn]⟩
  refine ⟨-∑ j ∈ Icc 2 k, fac r j * bracket r j,
    neg_pos.mpr (prefix_neg hr hL (mem_Icc.mp hk).1), ?_⟩
  set ε := -∑ j ∈ Icc 2 k, fac r j * bracket r j with hε
  have e (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℝ) :
      ∑ j ∈ Icc 2 k, (fac r j * bracket r j + if j = 2 then ε else 0) * f j =
        ∑ j ∈ Icc 2 k, fac r j * bracket r j * f j + ε * f 2 := by
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq' (Icc 2 k) 2 (fun j => ε * f j)]
    simp [hk]
  have h := NTAbel.decreasing_sum
    (fun j => fac r j * bracket r j + if j = 2 then ε else 0) d (m := 2) (n := n)
    (fun k hk hkn => by
      have h1 := hmax k (mem_Icc.mpr ⟨hk, hkn⟩)
      have h2 := e k hk (fun _ => 1)
      simp only [mul_one] at h2
      rw [h2]
      linarith) hd h0
  rw [e n hn] at h
  linarith

/-- **Polynomial avoidance step.** No sign, descent or normalization hypothesis remains. The last
hypothesis is needed for strictness only: a unit mass on one row must have a strict deletion. -/
theorem poly_lt (hr : 0 < r) (hL : rate r ≤ Real.log (1+r))
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 < W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ rate r * W A) :
    poly s u W (1 - 1/(1+r)) ≤ (1+r) * poly s u W (-(1/(1+r))) ∧
    ((∀ i ∈ s, u i = 1 → W {i} < rate r * W ∅) →
      poly s u W (1 - 1/(1+r)) < (1+r) * poly s u W (-(1/(1+r)))) := by
  have hw' := fun A hA => (hw A hA).le
  have hR := rate_pos hr
  have desc := factorial_descent hu hm hw' hR hd
  obtain ⟨ε, hε, ht⟩ := tail_neg hr hL (d := D s u W r) (n := #s + 2) (by omega)
    (fun j _ _ => (desc j).2) (desc _).1
  have h2 : 0 ≤ D s u W r 2 := (desc 2).1
  have h10 : D s u W r 1 ≤ D s u W r 0 := (desc 0).2
  have hp := poly_sub s u W hr
  have hεd := mul_nonneg hε.le h2
  have hrd := mul_nonneg hr.le (sub_nonneg.mpr h10)
  refine ⟨by linarith, fun hs => ?_⟩
  rcases h2.lt_or_eq with h2 | h2
  · linarith [mul_pos hε h2]
  suffices D s u W r 1 < D s u W r 0 by linarith [mul_pos hr (sub_pos.mpr this)]
  have c0 : D s u W r 0 = W ∅ := by simp [D, coeff]
  have c1 : D s u W r 1 = (∑ i ∈ s, u i * W {i}) / rate r := by
    simp [D, coeff, powersetCard_one]
  rw [c0, c1, div_lt_iff₀ hR]
  have single (i : ι) (hi : i ∈ s) : W {i} ≤ rate r * W ∅ := by
    simpa using hd ∅ (empty_subset _) i hi (notMem_empty _)
  have hW := mul_pos hR (hw ∅ (empty_subset _))
  rcases hm.lt_or_eq with hm | hm
  · calc ∑ i ∈ s, u i * W {i} ≤ ∑ i ∈ s, u i * (rate r * W ∅) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (single i hi) (hu i hi)
      _ = (∑ i ∈ s, u i) * (rate r * W ∅) := (sum_mul ..).symm
      _ < 1 * (rate r * W ∅) := mul_lt_mul_of_pos_right hm hW
      _ = _ := by ring
  -- the quadratic coefficient vanishes, so the unit mass sits on one index
  have c2 : coeff s u W 2 = 0 := by
    have h3 : D s u W r 2 = 0 := h2.symm
    unfold D at h3
    have : (rate r ^ 2) ≠ 0 := (pow_pos hR 2).ne'
    simpa [this, Nat.factorial] using h3
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ s, 0 < u i := by
    by_contra h
    push Not at h
    linarith [sum_nonpos h]
  have zero : ∀ k ∈ s, k ≠ i → u k = 0 := by
    intro k hk hki
    have hsub : ({i, k} : Finset ι) ⊆ s := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have h := (sum_eq_zero_iff_of_nonneg fun A hA =>
      mul_nonneg (prod_nonneg fun y hy => hu y ((mem_powersetCard.mp hA).1 hy))
        (hw' A (mem_powersetCard.mp hA).1)).mp c2 {i, k}
        (mem_powersetCard.mpr ⟨hsub, card_pair hki.symm⟩)
    rw [prod_pair hki.symm] at h
    simpa [(hw _ hsub).ne', hpos.ne'] using h
  have one : u i = 1 := by rw [← hm, sum_eq_single_of_mem i hi zero]
  rw [sum_eq_single_of_mem i hi fun k hk hki => by rw [zero k hk hki, zero_mul], one, one_mul,
    mul_comm]
  exact mul_comm (W ∅) _ ▸ hs i hi one

end Neutral
