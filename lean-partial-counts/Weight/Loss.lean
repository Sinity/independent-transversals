import Activity.RingCompare

/-!
# The loss of the occupancies against the ring
-/

section PolyPart

/-!
## The polynomial step with losses

One row less gives a lower bound with an error `D i` for each deleted row. The first theorem bounds the
expansion about the neutral weight. The second one solves the resulting inequality for the error.
-/

open Finset NTCoeff
open scoped Classical
namespace Weight
open Neutral

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}

/-- The coefficient of the terms of degree two and more. -/
noncomputable def quad (r A0 P T M : ℝ) : ℝ :=
  A0*r^2 - (1-r)^2 + r*P + (A0*r^3 + (1-r)^3)*(M/3) + T*(M^2/12) +
    (A0*r^5 + (1-r)^5)*(M^3/60/(1-M/6))

/-- The terms of degree three and more. -/
theorem tail {c : ℕ → ℝ} {r a A0 T M : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hA : 0 ≤ A0) (hM : 0 ≤ M) (hM6 : M < 6) (hc0 : ∀ j, 0 ≤ c j)
    (hcon : ∀ j : ℕ, ((j:ℝ)+1) * c (j+1) ≤ M * c j) (hT : 0 ≤ T) (h4 : A0*r^4 - a^4 ≤ T) (n : ℕ) :
    ∑ j ∈ Ico 3 (n+3), (A0*r^j - (-a)^j) * c j ≤
      ((A0*r^3 + a^3)*(M/3) + T*(M^2/12) + (A0*r^5 + a^5)*(M^3/60/(1-M/6))) * c 2 := by
  have c3 : c 3 ≤ M/3 * c 2 := by have := hcon 2; norm_num at this; linarith
  have c4 : c 4 ≤ M^2/12 * c 2 := by
    have := hcon 3; norm_num at this
    nlinarith [mul_le_mul_of_nonneg_left c3 hM]
  have c5 : c 5 ≤ M^3/60 * c 2 := by
    have := hcon 4; norm_num at this
    nlinarith [mul_le_mul_of_nonneg_left c4 hM]
  have hq : 0 < 1 - M/6 := by linarith
  have g (N : ℕ) (hN : 5 ≤ N) : ∑ j ∈ Ico 5 N, c j ≤ M^3/60/(1-M/6) * c 2 := by
    have := geom_part (f := c) (q := M/6) (k := 5) hc0 (fun j hj => by
      have hj' : (5:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [hcon j, mul_le_mul_of_nonneg_right hj' (hc0 (j+1))]) hN
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith
  -- add zero terms
  have ext : ∑ j ∈ Ico 3 (n+3), (A0*r^j - (-a)^j) * c j ≤
      ∑ j ∈ Ico 3 5, max ((A0*r^j - (-a)^j) * c j) 0 + ∑ j ∈ Ico 5 (n+5), max ((A0*r^j - (-a)^j) * c j) 0 := by
    rw [sum_Ico_consecutive _ (by norm_num) (by omega)]
    exact (sum_le_sum fun j _ => le_max_left _ (0:ℝ)).trans
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun j _ _ => le_max_right _ _)
  have e3 : max ((A0*r^3 - (-a)^3) * c 3) 0 ≤ (A0*r^3 + a^3)*(M/3) * c 2 := by
    refine max_le ?_ (by have := hc0 2; positivity)
    rw [show A0*r^3 - (-a)^3 = A0*r^3 + a^3 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left c3 (by positivity)
  have e4 : max ((A0*r^4 - (-a)^4) * c 4) 0 ≤ T*(M^2/12) * c 2 := by
    refine max_le ?_ (by have := hc0 2; positivity)
    rw [show A0*r^4 - (-a)^4 = A0*r^4 - a^4 by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_right h4 (hc0 4)).trans (mul_le_mul_of_nonneg_left c4 hT)
  have e5 : ∑ j ∈ Ico 5 (n+5), max ((A0*r^j - (-a)^j) * c j) 0 ≤
      (A0*r^5 + a^5)*(M^3/60/(1-M/6)) * c 2 := by
    have : ∑ j ∈ Ico 5 (n+5), max ((A0*r^j - (-a)^j) * c j) 0 ≤
        ∑ j ∈ Ico 5 (n+5), (A0*r^5 + a^5) * c j := by
      refine sum_le_sum fun j hj => max_le (mul_le_mul_of_nonneg_right ?_ (hc0 j))
        (mul_nonneg (by positivity) (hc0 j))
      have hj5 := (mem_Ico.mp hj).1
      have h3 : r^j ≤ r^5 := pow_le_pow_of_le_one hr hr1 hj5
      have h4 : a^j ≤ a^5 := pow_le_pow_of_le_one ha ha1 hj5
      have h5 : -(a^j) ≤ (-a)^j := by
        rw [neg_pow]
        rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith [pow_nonneg ha j]
      have := mul_le_mul_of_nonneg_left h3 hA
      linarith
    refine this.trans ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g _ (by omega)) (by positivity)
  refine ext.trans ?_
  rw [show Ico 3 5 = {3, 4} by decide, sum_pair (by norm_num)]
  linarith

/-- **Polynomial step with losses.** `D i` is the error of the bound that deletes row `i`, and `U` is a
lower bound for the quotients of long paths. -/
theorem loss_poly {r d d' H M P T U : ℝ} {D : ι → ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hM : 0 ≤ M) (hM6 : M < 6) (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hd0' : 0 ≤ d') (hdr : d ≤ r)
    (hrel : d * (1/r + d') = r * d') (hD : ∀ i ∈ s, 0 ≤ D i) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (h4 : ((1-r) + d*H)*r^4 - (1-r)^4 ≤ T)
    (main : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) ≤ P * coeff s u W 2 +
      ∑ i ∈ s, u i * (D i * W {i}) - ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0) :
    ((1-r) + d*H) * poly s u W r - poly s u W (-(1-r)) ≤
      -(1 - ((1-r) + d*H)) * (1 - ∑ i ∈ s, u i) * W ∅ + quad r ((1-r) + d*H) P T M * coeff s u W 2 +
        r * ∑ i ∈ s, u i * (D i * W {i}) -
        (1 - ((1-r) + d*H)) * ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0 := by
  set a := 1-r with ha
  set σ := ∑ i ∈ s, u i with hσ
  set c := coeff s u W with hc
  set A0 := a + d*H with hA0
  have ha0 : 0 < a := by linarith
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ M * c j := contraction hu hm hw hM hd j
  have hdH : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have hdH0 : 0 ≤ d*H := mul_nonneg hd0 hH
  have hA2 : 0 ≤ 1 - A0 := by linarith
  have hA3 : 1 - A0 ≤ r := by linarith
  have e0 : c 0 = W ∅ := by simp [hc, coeff]
  have e1 : c 1 = ∑ i ∈ s, u i * W {i} := by simp [hc, coeff, powersetCard_one]
  have hDs : 0 ≤ ∑ i ∈ s, u i * (D i * W {i}) := sum_nonneg fun i hi =>
    mul_nonneg (hu i hi) (mul_nonneg (hD i hi) (hw _ (by simpa using hi)))
  have low : -(1-A0) * c 0 + (A0*r + a) * c 1 ≤
      -(1-A0) * (1-σ) * c 0 + r * (P * c 2) + r * ∑ i ∈ s, u i * (D i * W {i}) -
        (1-A0) * ∑ i ∈ s, u i * max (W ∅ - W {i}/U) 0 := by
    have h1 : A0*r + a ≤ (1-A0) * (1/r - r + d'*H) := by
      have : (1-A0) * (1/r - r + d'*H) - (A0*r + a) = d*d'*(H*(1-H)) := by
        have hrr : r * (1/r) = 1 := by field_simp
        simp only [hA0, ha]
        linear_combination (-H)*hrel + hrr
      have := mul_nonneg (mul_nonneg hd0 hd0') (mul_nonneg hH (sub_nonneg.mpr hH1))
      linarith
    have h3 : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) =
        (1/r - r + d'*H) * c 1 - σ * c 0 := by
      rw [e0, e1, hσ, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3] at main
    have h4 := mul_le_mul_of_nonneg_right h1 (hc0 1)
    have h5 := mul_le_mul_of_nonneg_left main hA2
    have h7 := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hP (hc0 2))
    have h8 := mul_le_mul_of_nonneg_right hA3 hDs
    linarith
  have ht := tail hr.le hr1.le ha0.le (by linarith) (show 0 ≤ A0 by linarith) hM hM6 hc0 hcon hT h4 #s
  have split : A0 * poly s u W r - poly s u W (-a) = (-(1-A0) * c 0 + (A0*r + a) * c 1) +
      (A0*r^2 - a^2) * c 2 + ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c j := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib,
      sum_congr rfl (g := fun j => (A0*r^j - (-a)^j) * c j) fun j _ => by simp only [hc]; ring,
      ← sum_range_add_sum_Ico _ (show 3 ≤ #s+3 by omega)]
    congr 1
    simp only [sum_range_succ, sum_range_zero]
    ring
  rw [e0] at low
  rw [split, quad, ← ha, e0]
  linarith

/-- A sum over ordered pairs, symmetrized. -/
theorem pair_bound {u t D : ι → ℝ} {w h : ℝ} (hu : ∀ i ∈ s, 0 ≤ u i)
    (hw : ∀ i ∈ s, ∀ k ∈ s, |t i - t k| ≤ w) (hD : ∀ i ∈ s, 0 ≤ D i ∧ D i ≤ 2*h) :
    ∑ i ∈ s, u i * (D i * ∑ k ∈ s, u k * (t i - t k)) ≤
      w * h * ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k := by
  have e1 : ∑ i ∈ s, u i * (D i * ∑ k ∈ s, u k * (t i - t k)) =
      ∑ i ∈ s, ∑ k ∈ s, u i * u k * (D i * (t i - t k)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ i ∈ s, ∑ k ∈ s, u i * u k * (D i * (t i - t k)) =
      ∑ i ∈ s, ∑ k ∈ s, u i * u k * (D k * (t k - t i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have key : 2 * ∑ i ∈ s, ∑ k ∈ s, u i * u k * (D i * (t i - t k)) ≤
      2 * (w * h * ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k) := by
    rw [two_mul]
    nth_rw 2 [e2]
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← add_sum_erase s _ hi, sub_self, mul_zero, mul_zero, zero_add, zero_add,
      mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_of_mem_erase hk
    have a1 := abs_le.mp (hw i hi k hk')
    have a2 := hD i hi
    have a3 := hD k hk'
    have a4 : (D i - D k) * (t i - t k) ≤ 2*h*w := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (hw i hi k hk') (abs_nonneg _)
        (by linarith)
    have := mul_le_mul_of_nonneg_left a4 (mul_nonneg (hu i hi) (hu k hk'))
    linarith
  rw [e1]
  linarith

/-- **Solving for the error.** -/
theorem close {u t D : ι → ℝ} {r M U h g γ κ Q x : ℝ} (hr : 0 < r) (hU : 0 < U) (hUM : U ≤ M)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (ht : ∀ i ∈ s, t i ≤ M)
    (hD : ∀ i ∈ s, 0 ≤ D i ∧ D i ≤ 2*g) (hg : 0 ≤ g) (hh : 0 ≤ h) (hx : x ≤ h) (hκ : h*(r*M) ≤ κ)
    (hγ : r*M ≤ γ*(1+r*M)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hQ : 0 ≤ Q)
    (main : x * (1 + r * ∑ i ∈ s, u i * t i) ≤ -κ * (1 - ∑ i ∈ s, u i) + Q +
      r * ∑ i ∈ s, u i * (D i * t i) - κ * ∑ i ∈ s, u i * max (1 - t i / U) 0) :
    x ≤ γ * ∑ i ∈ s, u i * D i +
      (Q + r*γ*((M-U)*g) * ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k)/(1+r*U) := by
  have hM : 0 < M := hU.trans_le hUM
  set σ := ∑ i ∈ s, u i with hσ
  set S := ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i hi => mul_nonneg (hu i hi)
    (sum_nonneg fun k hk => hu k (mem_of_mem_erase hk))
  set T : ι → ℝ := fun i => max (t i) U with hTd
  have hT (i) (hi : i ∈ s) : U ≤ T i ∧ T i ≤ M := ⟨le_max_right _ _, max_le (ht i hi) hUM⟩
  set Λ := 1 + r * (∑ i ∈ s, u i * T i + (1-σ)*M) with hΛ
  have hq : 0 ≤ r*γ*((M-U)*g) := by
    have := sub_nonneg.mpr hUM
    positivity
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
  have m3 : r * ∑ i ∈ s, u i * (D i * T i) - γ * Λ * ∑ i ∈ s, u i * D i ≤ r*γ*((M-U)*g) * S := by
    have p := pair_bound (s := s) (u := u) (t := T) (D := D) (w := M-U) (h := g) hu
      (fun i hi k hk => abs_le.mpr ⟨by linarith [hT i hi, hT k hk], by linarith [hT i hi, hT k hk]⟩) hD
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
    have := mul_le_mul_of_nonneg_left p (mul_nonneg hr.le hγ0)
    rw [e, ← hS] at *
    linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hrU]
  rcases le_total (x - γ * ∑ i ∈ s, u i * D i) 0 with h0 | h0
  · have := mul_nonpos_of_nonpos_of_nonneg h0 hrU.le
    have := mul_nonneg hq hS0
    linarith
  · have := mul_le_mul_of_nonneg_left m2 h0
    linarith

end Weight

end PolyPart

section CrudePart

/-!
## A crude bound for avoidance above the threshold

Marks of mass `σ ≤ 1` are avoided with probability at least `b + 13/100 * (1 - σ)`, for vacancy weights
at least `z + b * (2 - mass)`.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

/-- The constants of the crude bound. `M` bounds all quotients. -/
structure Crude (z b M : ℝ) : Prop where
  z_pos : 0 < z
  pos : 0 < b
  sq : b ≤ (1-b)^2
  lt : b < 1
  M_pos : 0 < M
  rate : 1 ≤ M*(z+2*b)
  exp : b * Real.exp M ≤ 1
  gain : 13/100 * Real.exp ((1-b)*M) ≤ 1-b

section Polynomial

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {z b M : ℝ}

/-- The contraction with the total mass. -/
theorem descent (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A) (hM : 0 < M)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A) (j : ℕ) :
    0 ≤ coeff s u W j * j.factorial / M^j ∧
    coeff s u W (j+1) * (j+1).factorial / M^(j+1) ≤ (∑ i ∈ s, u i) * W ∅ ∧
    coeff s u W j * j.factorial / M^j ≤ W ∅ := by
  have desc := factorial_descent hu hm hw hM hd
  set d : ℕ → ℝ := fun j => coeff s u W j * j.factorial / M^j with hdd
  have hanti : Antitone d := antitone_nat_of_succ_le fun j => (desc j).2
  have e0 : d 0 = W ∅ := by simp [hdd, coeff]
  have e1 : d 1 ≤ (∑ i ∈ s, u i) * W ∅ := by
    have : coeff s u W 1 = ∑ i ∈ s, u i * W {i} := by simp [coeff, powersetCard_one]
    simp only [hdd, this, Nat.factorial, pow_one]
    norm_num
    rw [div_le_iff₀ hM, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have := hd ∅ (empty_subset _) i hi (notMem_empty _)
    rw [insert_empty_eq] at this
    linarith [mul_le_mul_of_nonneg_left this (hu i hi)]
  exact ⟨(desc j).1, (hanti (by omega : 1 ≤ j+1)).trans e1, (hanti (Nat.zero_le j)).trans e0.le⟩

/-- The upper bound by the exponential function. -/
theorem poly_exp (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A) (hM : 0 < M)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A) {x : ℝ} (hx : 0 ≤ x) :
    poly s u W x ≤ Real.exp (x*M) * W ∅ := by
  have hW := hw ∅ (empty_subset _)
  rw [poly_eq]
  calc _ = ∑ j ∈ range (#s+3), (x*M)^j/j.factorial * (coeff s u W j * j.factorial / M^j) := by
        refine sum_congr rfl fun j _ => ?_
        have := (pow_pos hM j).ne'
        rw [mul_pow]; field_simp
    _ ≤ ∑ j ∈ range (#s+3), (x*M)^j/j.factorial * W ∅ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (descent hu hm hw hM hd j).2.2 (by positivity)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _) hW

theorem crude_poly (h : Crude z b M) (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (hw : ∀ A ⊆ s, 0 ≤ W A) (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ M * W A) :
    (b + 13/100 * (1 - ∑ i ∈ s, u i)) * poly s u W (1-b) ≤ poly s u W (-b) := by
  have hM := h.M_pos
  have hb := h.pos
  have hb1 := h.lt
  have hW := hw ∅ (empty_subset _)
  set σ := ∑ i ∈ s, u i with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg hu
  set t : ℕ → ℝ := fun j => (b*(1-b)^j - (-b)^j) * (M^j/j.factorial) with ht
  have t0 (j : ℕ) : 0 ≤ t (j+1) := by
    refine mul_nonneg ?_ (by positivity)
    have h1 : 0 < 1-b := by linarith
    rcases Nat.even_or_odd (j+1) with he | ho
    · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by obtain ⟨l, hl⟩ := he; omega⟩
      rw [he.neg_pow]
      have hk : b^k ≤ (1-b)^k := pow_le_pow_left₀ hb.le (by nlinarith [h.sq]) k
      have := mul_le_mul h.sq hk (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left this hb.le
      rw [show b^(k+1+1) = b*(b*b^k) by ring, show (1-b)^(k+1+1) = (1-b)^2*(1-b)^k by ring]
      linarith
    · rw [ho.neg_pow]
      have := pow_pos hb (j+1)
      have := mul_pos hb (pow_pos h1 (j+1))
      linarith
  -- the whole series
  have hs (y : ℝ) : HasSum (fun n : ℕ => y^n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have total : HasSum t (b * Real.exp ((1-b)*M) - Real.exp (-b*M)) := by
    convert ((hs ((1-b)*M)).mul_left b).sub (hs (-b*M)) using 1
    funext j
    rw [ht, mul_pow, mul_pow]; ring
  have tot : b * Real.exp ((1-b)*M) - Real.exp (-b*M) ≤ 0 := by
    rw [show (1-b)*M = M + -b*M by ring, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_right h.exp (Real.exp_pos (-b*M)).le]
  have part : ∑ j ∈ range (#s+2), t (j+1) ≤ 1-b := by
    have h1 := sum_le_hasSum (range (#s+3)) (fun j hj => by
      obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by simp only [mem_range] at hj; omega⟩
      exact t0 k) total
    rw [sum_range_succ'] at h1
    have : t 0 = b-1 := by simp [ht]
    linarith
  have e : b * poly s u W (1-b) - poly s u W (-b) =
      ∑ j ∈ range (#s+3), t j * (coeff s u W j * j.factorial / M^j) := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hp : M^j ≠ 0 := (pow_pos hM j).ne'
    simp only [ht]
    field_simp
  have main : b * poly s u W (1-b) - poly s u W (-b) ≤ -(1-b)*(1-σ)*W ∅ := by
    rw [e, sum_range_succ']
    have h1 : ∑ j ∈ range (#s+2), t (j+1) * (coeff s u W (j+1) * (j+1).factorial / M^(j+1)) ≤
        (1-b) * (σ * W ∅) := by
      calc _ ≤ ∑ j ∈ range (#s+2), t (j+1) * (σ * W ∅) := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (descent hu hm hw hM hd j).2.1 (t0 j)
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right part (mul_nonneg hσ0 hW)
    have h2 : t 0 * (coeff s u W 0 * (0:ℕ).factorial / M^0) = (b-1) * W ∅ := by simp [ht, coeff]
    rw [h2]
    linarith
  have up := mul_le_mul_of_nonneg_left (poly_exp hu hm hw hM hd (x := 1-b) (by linarith))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13/100) (sub_nonneg.mpr hm))
  have g := mul_le_mul_of_nonneg_right h.gain (mul_nonneg (sub_nonneg.mpr hm) hW)
  linarith

end Polynomial

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)] {z b M : ℝ}

/-- Deletion of one row. -/
theorem crude_deletion (h : Crude z b M) {C : Finset R} {i : R} (hi : i ∈ C)
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (hP : Partial G m) {v : R → ℝ}
    (hv : ∀ r, z + b*(2 - mass m r) ≤ v r)
    (ih : ∀ S : Set (Σ r, L r), ∑ r ∈ C.erase i, mark S m r ≤ 1 →
      (b + 13/100 * (1 - ∑ r ∈ C.erase i, mark S m r)) * FreeLabel.count G m v (C.erase i) ≤
        FreeLabel.count G (off S m) v (C.erase i)) :
    FreeLabel.count G m v (C.erase i) ≤ M * FreeLabel.count G m v C := by
  have hvp (r : R) : 0 < v r := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg h.z_pos (mul_nonneg h.pos.le (sub_nonneg.mpr (hP.rows r)))) (hv r)
  have hK := count_pos (G := G) hP.nonneg hvp (C.erase i)
  set K := FreeLabel.count G m v (C.erase i)
  have low : (z+2*b) * K ≤ FreeLabel.count G m v C := by
    rw [count_row hi]
    have e : (z+2*b) * K = (z + b*(2 - mass m i)) * K + ∑ a, m ⟨i, a⟩ * (b * K) := by
      rw [← sum_mul, ← mass]; ring
    rw [e]
    refine add_le_add (mul_le_mul_of_nonneg_right (hv i) hK.le)
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP.nonneg _))
    have hl := load_part_le hP (C.erase i) ⟨i, a⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) (ih _ hl)
    linarith
  have := mul_le_mul_of_nonneg_left low h.M_pos.le
  have := mul_le_mul_of_nonneg_right h.rate hK.le
  linarith

/-- **The crude bound.** -/
theorem crude (h : Crude z b M) (A : Finset R) : ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ),
    Partial G m → ∀ v : R → ℝ, (∀ r, z + b*(2 - mass m r) ≤ v r) →
    ∀ S : Set (Σ r, L r), ∑ r ∈ A, mark S m r ≤ 1 →
      (b + 13/100 * (1 - ∑ r ∈ A, mark S m r)) * FreeLabel.count G m v A ≤
        FreeLabel.count G (off S m) v A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    intro G m hP v hv S hS
    set m0 := off S m with hm0
    have h0 : Partial (strip G S) m0 := hP.strip S
    set v0 : R → ℝ := fun r => v r + b * mark S m r with hv0
    set W : Finset R → ℝ := fun B => FreeLabel.count (strip G S) m0 v0 (A \ B) with hW
    have hu0 : ∀ i, 0 ≤ mark S m i := mark_nonneg hP.nonneg S
    have hmass (r : R) : mass m0 r = mass m r - mark S m r := mass_off S m r
    have hv0' (r : R) : z + b*(2 - mass m0 r) ≤ v0 r := by
      rw [hmass]; simp only [hv0]; linarith [hv r]
    have hvp (r : R) : 0 < v r := lt_of_lt_of_le
      (add_pos_of_pos_of_nonneg h.z_pos (mul_nonneg h.pos.le (sub_nonneg.mpr (hP.rows r)))) (hv r)
    have hvp0 (r : R) : 0 < v0 r := add_pos_of_pos_of_nonneg (hvp r) (mul_nonneg h.pos.le (hu0 r))
    have e1 : FreeLabel.count (strip G S) m v A = poly A (mark S m) W (1-b) := by
      rw [count_isolated, poly, show (fun r => v r + mark S m r) =
        fun r => v0 r + (1-b) * mark S m r from funext fun r => by simp only [hv0]; ring]
      exact count_add (strip G S) v0 (fun r => (1-b) * mark S m r) A m0
    have e0 : FreeLabel.count G (off S m) v A = poly A (mark S m) W (-b) := by
      rw [← count_strip_off, poly, show v = fun r => v0 r + -b * mark S m r from funext fun r => by
        simp only [hv0]; ring]
      exact count_add (strip G S) v0 (fun r => -b * mark S m r) A m0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hpoly := crude_poly (s := A) (u := mark S m) (W := W) h (fun i _ => hu0 i) hS
      (fun B _ => (count_pos h0.nonneg hvp0 _).le)
      (fun B _ i hi hiB => by
        have hiC := mem_sdiff.mpr ⟨hi, hiB⟩
        simp only [hW, hins]
        exact crude_deletion h hiC h0 hv0' (ih _ (card_lt_card
          ((erase_ssubset hiC).trans_subset sdiff_subset)) _ rfl _ _ h0 _ hv0'))
    rw [e0]
    refine (mul_le_mul_of_nonneg_left ?_ ?_).trans hpoly
    · rw [← e1]
      exact count_le_strip hP.nonneg (fun r => (hvp r).le) S
    · have := h.pos
      have := sub_nonneg.mpr hS
      positivity

/-- All quotients are at most `M`. -/
theorem crude_quot (h : Crude z b M) {C : Finset R} {i : R} (hi : i ∈ C)
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (hP : Partial G m) {v : R → ℝ}
    (hv : ∀ r, z + b*(2 - mass m r) ≤ v r) :
    FreeLabel.count G m v (C.erase i) ≤ M * FreeLabel.count G m v C :=
  crude_deletion h hi hP hv (crude h _ G m hP v hv)

end Weight

end CrudePart

section RowPart

/-!
## Deleting one row, with an error for each label

The bound for the smaller system has an error `e w` for the label `w`. The spare capacity is treated as in
the bounds up to the threshold.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The sum after deleting the marks `S`, with their mass as vacancy weight, and the rows in `B`. -/
noncomputable def rest (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (r : ℝ)
    (S : Set (Σ r, L r)) (A B : Finset R) : ℝ :=
  FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) (A \ B)

/-- The total error of one row. -/
noncomputable def err (m e : (Σ r, L r) → ℝ) (i : R) : ℝ := ∑ a, m ⟨i, a⟩ * e ⟨i, a⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_off (S D : Set (Σ r, L r)) : off S (off D m) = off (D ∪ S) m := by
  funext v
  simp only [off, Set.mem_union]
  split_ifs <;> tauto

theorem partial_off (h : Partial G m) (S : Set (Σ r, L r)) : Partial G (off S m) where
  nonneg := off_nonneg h.nonneg S
  rows r := by rw [mass_off]; linarith [h.rows r, mark_nonneg h.nonneg S r]
  load v := (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (off_le h.nonneg S u)
    (by unfold conflict; split_ifs <;> norm_num)).trans (h.load v)

omit [Fintype R] in
theorem mark_off_le (hm : ∀ v, 0 ≤ m v) (S D : Set (Σ r, L r)) (i : R) :
    mark S (off D m) i ≤ mark S m i :=
  sum_le_sum fun a _ => by split_ifs; exacts [off_le hm D _, le_rfl]

omit [Fintype R] in
theorem lk_off_le (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (i k : R) :
    lk G (off S m) i k ≤ lk G m i k :=
  sum_le_sum fun _ _ => mul_le_mul (off_le hm S _) (mark_off_le hm _ S k)
    (mark_nonneg (off_nonneg hm S) _ _) (hm _)

/-- The spare capacity after deleting the marks and one row. -/
theorem spare_step' (h : Partial G m) (S : Set (Σ r, L r)) {A : Finset R} {i : R} (hi : i ∈ A)
    (hS : ∑ k ∈ A, mark S m k ≤ 1) :
    spare G m A ≤ spare G (off S m) (A.erase i) +
      (mass (off S m) i - ∑ k ∈ A.erase i, lk G (off S m) i k) := by
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hσ : ∑ k ∈ A, mark S m k = ∑ k ∈ A.erase i, mark S m k + mark S m i :=
    (sum_erase_add A _ hi).symm
  have e1 : ∑ j ∈ A, ∑ k ∈ A, lk G (off S m) j k ≤ ∑ j ∈ A, ∑ k ∈ A, lk G m j k :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => lk_off_le h.nonneg S j k
  rw [links_erase hi] at e1
  have e2 : ∑ k ∈ A, (mass m k - 1) =
      ∑ k ∈ A.erase i, (mass (off S m) k - 1) + ∑ k ∈ A.erase i, mark S m k + (mass m i - 1) := by
    rw [← sum_erase_add A _ hi, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hmass]; ring
  unfold spare
  rw [e2]
  linarith [hmass i]

/-- Deleting one row, from bounds with errors for the remaining rows. -/
theorem err_low {r η : ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {i : R} (hi : i ∈ A)
    {e : (Σ r, L r) → ℝ} (h : Partial G m)
    (ih : ∀ a, ((1-r) + del r #(A.erase i) * room G m (A.erase i) +
      η * (1 - ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k) - e ⟨i, a⟩) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G (off (nbr G ⟨i, a⟩) m) (vac (r/(1-r)) m) (A.erase i)) :
    (1/r - r + del r #(A.erase i) * (mass m i * room G m (A.erase i)) +
      η * (mass m i - ∑ k ∈ A.erase i, lk G m i k) - err m e i) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) A := by
  rw [count_row hi, vac_eq hr h1]
  have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left (ih a) (h.nonneg ⟨i, a⟩)
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  set K := FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i)
  set d := del r #(A.erase i)
  have e : ∑ a, m ⟨i, a⟩ * (((1-r) + d * room G m (A.erase i) + η *
      (1 - ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k) - e ⟨i, a⟩) * K) =
      (((1-r) + d * room G m (A.erase i) + η) * mass m i -
        η * ∑ k ∈ A.erase i, lk G m i k - err m e i) * K := by
    rw [← sum_load, mass, err, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  ring

/-- Deleting the marks and one row. The loss is a difference of products. -/
theorem err_drop {r η : ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {i : R} (hi : i ∈ A)
    {e : (Σ r, L r) → ℝ} (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1)
    (hη : 2 * del r #(A.erase i) ≤ η)
    (low : (1/r - r + del r #(A.erase i) * (mass (off S m) i * room G (off S m) (A.erase i)) +
      η * (mass (off S m) i - ∑ k ∈ A.erase i, lk G (off S m) i k) - err (off S m) e i) *
        rest G m r S A {i} ≤ rest G m r S A ∅) :
    (1/r - r + del r #(A.erase i) * room G m A) * rest G m r S A {i} - rest G m r S A ∅ ≤
    (del r #(A.erase i) * (min 1 (max (spare G m A) 0) *
      (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
        (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0)) +
      err (off S m) e i) * rest G m r S A {i} := by
  have h0 := partial_off h S
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hstep := spare_step' h S hi hS
  have hℓ := free_nonneg h0 (A.erase i) i
  have hx2 := h0.rows i
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hx0 : 0 ≤ mass (off S m) i := sum_nonneg fun a _ => h0.nonneg _
  have hK : 0 < rest G m r S A {i} := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hd : 0 < del r #(A.erase i) := del_pos hr _
  set m0 := off S m
  set K := rest G m r S A {i}
  set d := del r #(A.erase i)
  set ℓ := mass m0 i - ∑ k ∈ A.erase i, lk G m0 i k
  obtain ⟨-, p2, p3, -, -⟩ := prod_shift (A.erase i) (f := fun k => mass m k - 1)
    (u := mark S m) (fun k => by linarith [h.rows k]) (mark_nonneg h.nonneg S)
  set Q := ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0 with hQ
  have e : room G m0 (A.erase i) = min 1 (max (spare G m0 (A.erase i)) 0) * Q := by
    unfold room
    congr 1
    exact prod_congr rfl fun k _ => by rw [hmass]; congr 1; ring
  have e' : room G m A = min 1 (max (spare G m A) 0) * (max (mass m i - 1) 0 *
      ∏ k ∈ A.erase i, max (mass m k - 1) 0) := by
    unfold room; rw [mul_prod_erase A (fun k => max (mass m k - 1) 0) hi]
  have c := clip_step hℓ hstep
  have hxQ : 0 ≤ mass m0 i * Q := mul_nonneg hx0 p2
  have c1 := mul_le_mul_of_nonneg_right c hxQ
  have c2 : ℓ * (mass m0 i * Q) ≤ ℓ * 2 :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hx0 p3).trans hx2) hℓ
  have c3 : room G m A - mass m0 i * room G m0 (A.erase i) - 2*ℓ ≤
      min 1 (max (spare G m A) 0) * (max (mass m i - 1) 0 *
        ∏ k ∈ A.erase i, max (mass m k - 1) 0 - (mass m i - mark S m i) * Q) := by
    rw [e', e, ← hmass i]
    linarith
  have c4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 hd.le) hK.le
  have c5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hℓ) hK.le
  linarith

/-! ### The shares of the pairs -/

/-- The share of `k` in the loss of `i`, for three rows. -/
noncomputable def share3 (A : Finset R) (b a : R → ℝ) (i k : R) : ℝ :=
  max (b i * (∏ j ∈ (A.erase i).erase k, b j + ∏ j ∈ (A.erase i).erase k, a j)/2 -
    a k * ∏ j ∈ (A.erase i).erase k, a j) 0

omit [Fintype R] in
theorem share3_add {A : Finset R} (hA : #A = 3) {b a u : R → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (h1 : ∀ j, a j ≤ b j) (h2 : ∀ j, b j ≤ 1) (h3 : ∀ j, b j ≤ a j + u j)
    (hs : ∑ j ∈ A, u j ≤ 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A.erase i) :
    share3 A b a i k + share3 A b a k i ≤ 1 := by
  obtain ⟨l, hB⟩ := card_eq_one.mp (show #((A.erase i).erase k) = 1 by
    rw [card_erase_of_mem hk, card_erase_of_mem hi, hA])
  have hB' : (A.erase k).erase i = {l} := by rw [erase_right_comm, hB]
  rw [← add_sum_erase A _ hi, ← add_sum_erase _ _ hk, hB, sum_singleton] at hs
  unfold share3
  rw [hB, hB', prod_singleton, prod_singleton]
  have := shares (bp := 1) (ap := 1) (up := 0) (h0 i) (h0 k) (h0 l) zero_le_one (h1 i) (h1 k) (h1 l)
    le_rfl (h2 i) (h2 k) (h2 l) le_rfl (h3 i) (h3 k) (h3 l) (by norm_num) (by linarith) rfl
  convert this using 3 <;> ring

/-- The loss for three rows, distributed over the other rows. -/
theorem drop_three {A : Finset R} (hA : #A = 3) {i : R} (hi : i ∈ A) (h : Partial G m)
    (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g * (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
        (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0) ≤
      ∑ k ∈ A.erase i, mark S m k * share3 A (fun k => max (mass m k - 1) 0)
        (fun k => max (mass m k - 1 - mark S m k) 0) i k := by
  have hu0 := mark_nonneg h.nonneg S
  set b : R → ℝ := fun k => max (mass m k - 1) 0 with hb
  set a : R → ℝ := fun k => max (mass m k - 1 - mark S m k) 0 with ha
  have a0 (k : R) : 0 ≤ a k := le_max_right _ _
  have b0 (k : R) : 0 ≤ b k := le_max_right _ _
  have ba (k : R) : b k - a k ≤ mark S m k := by
    have : b k ≤ a k + mark S m k := max_le
      (by linarith [le_max_left (mass m k - 1 - mark S m k) 0]) (add_nonneg (a0 k) (hu0 k))
    linarith
  have hsh (k : R) : 0 ≤ share3 A b a i k := le_max_right _ _
  have hR : 0 ≤ ∑ k ∈ A.erase i, mark S m k * share3 A b a i k :=
    sum_nonneg fun k _ => mul_nonneg (hu0 k) (hsh k)
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ ∑ k ∈ A.erase i, mark S m k * share3 A b a i k)
    hg0).trans (mul_le_of_le_one_left hR hg1)
  change b i * ∏ k ∈ A.erase i, b k - (mass m i - mark S m i) * ∏ k ∈ A.erase i, a k ≤ _
  obtain ⟨k, l, hkl, hB⟩ := card_eq_two.mp (show #(A.erase i) = 2 by
    rw [card_erase_of_mem hi, hA])
  have hV := add_sum_erase A (mark S m) hi
  have hx := sub_nonneg.mpr (mark_le_mass h.nonneg S i)
  have ek : ({k, l} : Finset R).erase k = {l} := by grind
  have el : ({k, l} : Finset R).erase l = {k} := by grind
  rw [hB, sum_pair hkl] at hV ⊢
  rw [prod_pair hkl, prod_pair hkl]
  have s1 : b i * (b l + a l)/2 - a k * a l ≤ share3 A b a i k := by
    unfold share3; rw [hB, ek, prod_singleton, prod_singleton]; exact le_max_left _ _
  have s2 : b i * (b k + a k)/2 - a l * a k ≤ share3 A b a i l := by
    unfold share3; rw [hB, el, prod_singleton, prod_singleton]; exact le_max_left _ _
  have s1' := mul_le_mul_of_nonneg_left s1 (hu0 k)
  have s2' := mul_le_mul_of_nonneg_left s2 (hu0 l)
  have hs0 := mul_nonneg (hu0 k) (hsh k)
  have hs1 := mul_nonneg (hu0 l) (hsh l)
  have hQ := mul_nonneg (a0 k) (a0 l)
  rcases le_total (mass m i - 1) 0 with h' | h'
  · have : b i = 0 := max_eq_right h'
    rw [this]
    have := mul_nonneg hx hQ
    linarith
  · have hbi : b i = mass m i - 1 := max_eq_left h'
    have h4 : (mark S m k + mark S m l) * (a k * a l) ≤ (mass m i - mark S m i - b i) * (a k * a l) :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    have t1 := mul_le_mul_of_nonneg_right (ba k)
      (mul_nonneg (b0 i) (add_nonneg (b0 l) (a0 l)))
    have t2 := mul_le_mul_of_nonneg_right (ba l)
      (mul_nonneg (b0 i) (add_nonneg (b0 k) (a0 k)))
    linarith

/-- **The sum over all deleted rows.** -/
theorem main_sum {r κ U : ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {n : ℕ} (hn : #A = n+1)
    (hA : 2 ≤ n) {E : R → ℝ} (h : Partial G m) (S : Set (Σ r, L r))
    (hS : ∑ k ∈ A, mark S m k ≤ 1)
    (hκ : κ = 2 ∨ (n ≤ 3 ∧ κ = 1)) (hU : 0 < U) (hU1 : U * (1/r - r + del r n) ≤ 1)
    (hE : ∀ i ∈ A, 0 ≤ E i)
    (drop : ∀ i ∈ A, (1/r - r + del r n * room G m A) * rest G m r S A {i} - rest G m r S A ∅ ≤
      (del r n * (min 1 (max (spare G m A) 0) *
        (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
          (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0)) +
        E i) * rest G m r S A {i}) :
    ∑ i ∈ A, mark S m i * ((1/r - r + del r n * room G m A) * rest G m r S A {i} -
        rest G m r S A ∅) ≤
      κ * ((1+r^2)/r * del r n) * coeff A (mark S m) (rest G m r S A) 2 +
        ∑ i ∈ A, mark S m i * (E i * rest G m r S A {i}) -
        ∑ i ∈ A, mark S m i * max (rest G m r S A ∅ - rest G m r S A {i}/U) 0 := by
  have h0 := partial_off h S
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  set u : R → ℝ := mark S m with hu
  have hu0 : ∀ i, 0 ≤ u i := mark_nonneg h.nonneg S
  set W := rest G m r S A with hW
  have hW0 (B : Finset R) : 0 < W B := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hd := del_pos hr n
  have hroom := room_bounds (G := G) h.rows A
  have hg0 : 0 ≤ min 1 (max (spare G m A) 0) := le_min zero_le_one (le_max_right _ _)
  have hc : 0 < (1+r^2)/r := by positivity
  -- the shares
  obtain ⟨sh, sh0, sh1, shd⟩ : ∃ sh : R → R → ℝ, (∀ i k, 0 ≤ sh i k) ∧
      (∀ i ∈ A, ∀ k ∈ A.erase i, sh i k + sh k i ≤ κ) ∧
      ∀ i ∈ A, min 1 (max (spare G m A) 0) *
        (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
          (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0) ≤
        ∑ k ∈ A.erase i, u k * sh i k := by
    have q1 (j : R) : max (mass m j - 1 - mark S m j) 0 ≤ max (mass m j - 1) 0 :=
      max_le_max (by linarith [hu0 j]) le_rfl
    have q2 (j : R) : max (mass m j - 1) 0 ≤ 1 := max_le (by linarith [h.rows j]) zero_le_one
    have q3 (j : R) : max (mass m j - 1) 0 ≤ max (mass m j - 1 - mark S m j) 0 + mark S m j :=
      max_le (by linarith [le_max_left (mass m j - 1 - mark S m j) 0])
        (add_nonneg (le_max_right _ _) (hu0 j))
    rcases hκ with rfl | ⟨hn3, rfl⟩
    · refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ _ _ _ => by norm_num, fun i hi => ?_⟩
      simp only [mul_one]
      exact drop_many h S ((single_le_sum (fun k _ => hu0 k) hi).trans hS) hg0 (min_le_left _ _)
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact ⟨share3 A (fun k => max (mass m k - 1) 0) (fun k => max (mass m k - 1 - mark S m k) 0),
          fun i k => le_max_right _ _, fun i hi k hk => share3_add (u := u) hn (fun j => le_max_right _ _)
            q1 q2 q3 hS hi hk, fun i hi => drop_three hn hi h S hS hg0 (min_le_left _ _)⟩
      · exact ⟨share A (fun k => max (mass m k - 1) 0) (fun k => max (mass m k - 1 - mark S m k) 0),
          fun i k => le_max_right _ _, fun i hi k hk => share_add (u := u) hn (fun j => le_max_right _ _)
            q1 q2 q3 hS hi hk, fun i hi => drop_four hn hi h S hS hg0 (min_le_left _ _)⟩
  -- one row
  have t (i : R) (hi : i ∈ A) : u i * ((1/r - r + del r n * room G m A) * W {i} - W ∅) ≤
      (1+r^2)/r * del r n * ∑ k ∈ A.erase i, u i * u k * sh i k * W (insert k {i}) +
        u i * (E i * W {i}) - u i * max (W ∅ - W {i}/U) 0 := by
    have hY : 0 ≤ ∑ k ∈ A.erase i, u k * sh i k := sum_nonneg fun k _ => mul_nonneg (hu0 k) (sh0 i k)
    have a4 : (∑ k ∈ A.erase i, u k * sh i k) * W {i} ≤
        (1+r^2)/r * ∑ k ∈ A.erase i, u k * sh i k * W (insert k {i}) := by
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu0 k) (sh0 i k))
      have e : A \ insert k {i} = (A \ {i}).erase k := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      simp only [hW, rest, e]
      exact count_le_erase hr h1 h0 (by rwa [sdiff_singleton_eq_erase])
    have a5 := mul_le_mul_of_nonneg_left a4 hd.le
    have a6 : (1/r - r + del r n * room G m A) * W {i} - W ∅ ≤
        (del r n * ∑ k ∈ A.erase i, u k * sh i k + E i) * W {i} - max (W ∅ - W {i}/U) 0 := by
      rcases le_total (W ∅ - W {i}/U) 0 with h' | h'
      · rw [max_eq_right h', sub_zero]
        refine (drop i hi).trans (mul_le_mul_of_nonneg_right ?_ (hW0 _).le)
        have := mul_le_mul_of_nonneg_left (shd i hi) hd.le
        linarith
      · rw [max_eq_left h']
        have b1 : (1/r - r + del r n) * W {i} ≤ W {i}/U := by
          rw [le_div_iff₀ hU]
          have := mul_le_mul_of_nonneg_right hU1 (hW0 {i}).le
          linarith
        have b2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le hroom.2) (hW0 {i}).le
        have b3 : 0 ≤ (del r n * ∑ k ∈ A.erase i, u k * sh i k + E i) * W {i} :=
          mul_nonneg (add_nonneg (mul_nonneg hd.le hY) (hE i hi)) (hW0 _).le
        linarith
    have a7 : (1/r - r + del r n * room G m A) * W {i} - W ∅ ≤
        (1+r^2)/r * del r n * ∑ k ∈ A.erase i, u k * sh i k * W (insert k {i}) + E i * W {i} -
          max (W ∅ - W {i}/U) 0 := by linarith
    refine (mul_le_mul_of_nonneg_left a7 (hu0 i)).trans_eq ?_
    have : ∑ k ∈ A.erase i, u i * u k * sh i k * W (insert k {i}) =
        u i * ∑ k ∈ A.erase i, u k * sh i k * W (insert k {i}) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this]; ring
  refine (sum_le_sum t).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  refine sub_le_sub_right (add_le_add_left ?_ _) _
  have b2 := pair_symm A fun i k => u i * u k * sh i k * W (insert k {i})
  have b3 : ∑ i ∈ A, ∑ k ∈ A.erase i, u i * u k * sh i k * W (insert k {i}) +
      ∑ i ∈ A, ∑ k ∈ A.erase i, u k * u i * sh k i * W (insert i {k}) ≤
      κ * (2 * coeff A u W 2) := by
    rw [coeff_two, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have c2 : (insert i {k} : Finset R) = insert k {i} := pair_comm i k
    have c3 : 0 ≤ u i * u k * W (insert k {i}) :=
      mul_nonneg (mul_nonneg (hu0 i) (hu0 k)) (hW0 _).le
    have := mul_le_mul_of_nonneg_left (sh1 i hi k hk) c3
    rw [c2]
    linarith
  have := mul_le_mul_of_nonneg_left (show ∑ i ∈ A, ∑ k ∈ A.erase i,
    u i * u k * sh i k * W (insert k {i}) ≤ κ * coeff A u W 2 by linarith) (mul_pos hc hd).le
  linarith

end Weight

end RowPart

section LossPart

/-!
## The total error above the threshold

`Err G μ r e A` bounds avoidance of the neighbours of any label `y`, in the rows `A` and after deleting any
set of labels, with the error `e y`. The errors for one more row are bounded by the errors for one row less
and by the pairs of rows in which `y` has conflicts.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m μ : (Σ r, L r) → ℝ}

/-- The products of the marked masses, over ordered pairs of rows. -/
noncomputable def pairs (A : Finset R) (u : R → ℝ) : ℝ := ∑ i ∈ A, u i * ∑ k ∈ A.erase i, u k

/-- The split mass: conflicts of one label with two different rows. -/
noncomputable def splitMass (G : SimpleGraph (Σ r, L r)) (μ : (Σ r, L r) → ℝ) : ℝ :=
  ∑ y, μ y * pairs univ (mark (nbr G y) μ)

omit [Fintype R] in
theorem pairs_nonneg {A : Finset R} {u : R → ℝ} (hu : ∀ i, 0 ≤ u i) : 0 ≤ pairs A u :=
  sum_nonneg fun i _ => mul_nonneg (hu i) (sum_nonneg fun k _ => hu k)

theorem pairs_mono {A : Finset R} {u u' : R → ℝ} (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ u' i) :
    pairs A u ≤ pairs univ u' := by
  have hu' (i) : 0 ≤ u' i := (hu i).trans (h i)
  refine (sum_le_sum fun i _ => mul_le_mul (h i) ?_ (sum_nonneg fun k _ => hu k) (hu' i)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ =>
      mul_nonneg (hu' i) (sum_nonneg fun k _ => hu' k))
  exact (sum_le_sum fun k _ => h k).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ A)) fun k _ _ => hu' k)

/-- **The expansion**, with the sum over the deleted rows as a hypothesis. -/
theorem expand {r M P T U : ℝ} {E : R → ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {n : ℕ}
    (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1)
    (hM : 0 ≤ M) (hM6 : M < 6)
    (hd : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → rest G m r S A (insert i B) ≤ M * rest G m r S A B)
    (hE : ∀ i ∈ A, 0 ≤ E i) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (h4 : ((1-r) + del r (n+1) * room G m A)*r^4 - (1-r)^4 ≤ T)
    (main : ∑ i ∈ A, mark S m i * ((1/r - r + del r n * room G m A) * rest G m r S A {i} -
        rest G m r S A ∅) ≤ P * coeff A (mark S m) (rest G m r S A) 2 +
      ∑ i ∈ A, mark S m i * (E i * rest G m r S A {i}) -
        ∑ i ∈ A, mark S m i * max (rest G m r S A ∅ - rest G m r S A {i}/U) 0) :
    ((1-r) + del r (n+1) * room G m A) * poly A (mark S m) (rest G m r S A) r -
        FreeLabel.count G (off S m) (vac (r/(1-r)) m) A ≤
      -(1 - ((1-r) + del r (n+1) * room G m A)) * (1 - ∑ i ∈ A, mark S m i) * rest G m r S A ∅ +
        quad r ((1-r) + del r (n+1) * room G m A) P T M * coeff A (mark S m) (rest G m r S A) 2 +
        r * ∑ i ∈ A, mark S m i * (E i * rest G m r S A {i}) -
        (1 - ((1-r) + del r (n+1) * room G m A)) *
          ∑ i ∈ A, mark S m i * max (rest G m r S A ∅ - rest G m r S A {i}/U) 0 ∧
    FreeLabel.count G m (vac (r/(1-r)) m) A ≤ poly A (mark S m) (rest G m r S A) r ∧
    poly A (mark S m) (rest G m r S A) (-(1-r)) = FreeLabel.count G (off S m) (vac (r/(1-r)) m) A := by
  have h0 := partial_off h S
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hu0 := mark_nonneg h.nonneg S
  have hroom := room_bounds (G := G) h.rows A
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hW (B : Finset R) : rest G m r S A B =
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A \ B) := by
    rw [rest, count_strip_off]
  have e1 : FreeLabel.count (strip G S) m (vac (r/(1-r)) m) A =
      poly A (mark S m) (rest G m r S A) r := by
    rw [count_isolated, poly, show (fun k => vac (r/(1-r)) m k + mark S m k) =
      fun k => vac (r/(1-r)) (off S m) k + r * mark S m k from funext fun k => by
        simp only [vac_eq hr h1, hmass]; ring]
    simp only [hW]
    exact count_add (strip G S) (vac (r/(1-r)) (off S m)) (fun k => r * mark S m k) A (off S m)
  have e0 : poly A (mark S m) (rest G m r S A) (-(1-r)) =
      FreeLabel.count G (off S m) (vac (r/(1-r)) m) A := by
    rw [← count_strip_off (G := G) S, poly, show vac (r/(1-r)) m =
      fun k => vac (r/(1-r)) (off S m) k + -(1-r) * mark S m k from funext fun k => by
        simp only [vac_eq hr h1, hmass]; ring]
    simp only [hW]
    exact (count_add (strip G S) (vac (r/(1-r)) (off S m)) (fun k => -(1-r) * mark S m k) A
      (off S m)).symm
  refine ⟨?_, ?_, e0⟩
  · rw [← e0]
    exact loss_poly hr h1 (fun i _ => hu0 i) hS
      (fun B _ => (count_pos h0.nonneg (vac_pos hs h0.rows) _).le) hM hM6 hd hroom.1 hroom.2
      (del_pos hr _).le (del_pos hr _).le (del_anti hr h1.le (Nat.zero_le _)) (del_rel hr n) hE hP hT h4
      main
  · rw [← e1]
    exact count_le_strip h.nonneg (fun k => (vac_pos hs h.rows k).le) S

/-- Avoidance of the neighbours of a label `y`, with the error `e y`. -/
def Err (G : SimpleGraph (Σ r, L r)) (μ : (Σ r, L r) → ℝ) (r : ℝ) (e : (Σ r, L r) → ℝ)
    (A : Finset R) : Prop :=
  ∀ (y : Σ r, L r) (D : Set (Σ r, L r)),
    ((1-r) + del r #A * room G (off D μ) A +
      13/100 * (1 - ∑ i ∈ A, mark (nbr G y) (off D μ) i) - e y) *
        FreeLabel.count G (off D μ) (vac (r/(1-r)) (off D μ)) A ≤
      FreeLabel.count G (off (nbr G y) (off D μ)) (vac (r/(1-r)) (off D μ)) A

/-- The scalar conditions for all steps. -/
structure Base (r b M h γ : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  sq : r^2 ≤ 1/2
  crude : Crude ((1-r)^2/r) b M
  M6 : M < 6
  le : b ≤ 1-r
  h_nonneg : 0 ≤ h
  h_ge : (1-r) - b + del r 2 ≤ h
  gap : 13/100 * Real.exp (r*M) + h*(r*M) ≤ r - del r 2
  γ_ge : r*M ≤ γ*(1+r*M)
  γ_nonneg : 0 ≤ γ
  γ_le : γ ≤ 1
  half : 2 * del r 2 ≤ 13/100

/-- The scalar conditions for the step from `n` to `n + 1` rows. -/
structure Step (r M h γ : ℝ) (n : ℕ) (g q : ℝ) : Prop where
  ex : ∃ κ U T K : ℝ, (n = 1 ∧ κ = 0 ∨ 2 ≤ n ∧ (κ = 2 ∨ (n ≤ 3 ∧ κ = 1))) ∧ 0 < U ∧ U ≤ M ∧
    U * (1/r - r + del r n) ≤ 1 ∧ 0 ≤ T ∧ ((1-r) + del r (n+1))*r^4 - (1-r)^4 ≤ T ∧ 0 ≤ K ∧
    quad r ((1-r) + del r (n+1)) (κ * ((1+r^2)/r * del r n)) T M ≤ K ∧
    K*(M^2/2) + r*γ*((M-U)*g) ≤ q*(1+r*U)

theorem partial_strip (h : Partial G m) (S : Set (Σ r, L r)) : Partial (strip G S) m where
  nonneg := h.nonneg
  rows := h.rows
  load v := (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by
    unfold conflict
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1⟩ h2
    · exact zero_le_one
    · exact le_rfl) (h.nonneg u)).trans (h.load v)

theorem vac_ge {r b : ℝ} (hr : 0 < r) (h1 : r < 1) (hb : b ≤ 1-r) (h : Partial G m) (k : R) :
    (1-r)^2/r + b*(2 - mass m k) ≤ vac (r/(1-r)) m k := by
  rw [vac_eq hr h1]
  have : (1-r)^2/r = 1/r - 2 + r := by field_simp; ring
  rw [this]
  nlinarith [h.rows k]

omit [Fintype R] in
theorem err_le {e : (Σ r, L r) → ℝ} {g : ℝ} (hm : ∀ v, 0 ≤ m v) (h2 : ∀ r, mass m r ≤ 2) (hg : 0 ≤ g)
    (he : ∀ v, 0 ≤ e v ∧ e v ≤ g) (i : R) : 0 ≤ err m e i ∧ err m e i ≤ 2*g := by
  refine ⟨sum_nonneg fun a _ => mul_nonneg (hm _) (he _).1, ?_⟩
  calc err m e i ≤ ∑ a, m ⟨i, a⟩ * g := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (he _).2 (hm _)
    _ = mass m i * g := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h2 i) hg

/-- The new error. -/
noncomputable def next (G : SimpleGraph (Σ r, L r)) (μ e : (Σ r, L r) → ℝ) (h γ q : ℝ)
    (y : Σ r, L r) : ℝ :=
  min h (γ * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i + q * pairs univ (mark (nbr G y) μ))

/-- **One step for the errors.** -/
theorem err_step {r b M h h' γ g q : ℝ} (B : Base r b M h γ) {n : ℕ} (C : Step r M h γ n g q)
    (hh : (1-r) - b + del r (n+1) ≤ h')
    (hμ : Partial G μ) {e : (Σ r, L r) → ℝ} (hg : 0 ≤ g) (he : ∀ v, 0 ≤ e v ∧ e v ≤ g) (hq : 0 ≤ q)
    (ih : ∀ A : Finset R, #A = n → Err G μ r e A) {A : Finset R} (hA : #A = n+1) :
    Err G μ r (next G μ e h' γ q) A := by
  intro y D
  obtain ⟨κ, U, T, K, hκ, hU, hUM, hU1, hT, h4, hK, hKq, hQ⟩ := C.ex
  have hr := B.pos
  have h1 := B.lt
  have hM := B.crude.M_pos
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hp := partial_off hμ D
  set m := off D μ with hm
  set S := nbr G y with hSd
  have h0 := partial_off hp S
  have hS : ∑ k ∈ A, mark S m k ≤ 1 := load_part_le hp A y
  have hu0 := mark_nonneg hp.nonneg S
  have hroom := room_bounds (G := G) hp.rows A
  set W := rest G m r S A with hW
  have hW0 (B : Finset R) : 0 < W B := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hn1 : 1 ≤ n := by rcases hκ with h | h <;> omega
  have hdn := del_pos hr n
  have hdn1 := del_pos hr (n+1)
  have hd2 : del r (n+1) ≤ del r 2 := del_anti hr h1.le (by omega)
  have hce (i : R) (hi : i ∈ A) : #(A.erase i) = n := by rw [card_erase_of_mem hi, hA]; rfl
  have hquot : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → W (insert i B) ≤ M * W B := by
    intro B' _ i hi hiB
    have e : A \ insert i B' = (A \ B').erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    simp only [hW, rest, e]
    exact crude_quot B.crude (mem_sdiff.mpr ⟨hi, hiB⟩) h0 (vac_ge hr h1 B.le h0)
  set E : R → ℝ := err (off S m) e with hE
  have hEb (i : R) : 0 ≤ E i ∧ E i ≤ 2*g := err_le h0.nonneg h0.rows hg he i
  -- the sum over the deleted rows
  have main : ∑ i ∈ A, mark S m i * ((1/r - r + del r n * room G m A) * W {i} - W ∅) ≤
      κ * ((1+r^2)/r * del r n) * coeff A (mark S m) W 2 + ∑ i ∈ A, mark S m i * (E i * W {i}) -
        ∑ i ∈ A, mark S m i * max (W ∅ - W {i}/U) 0 := by
    rcases hκ with ⟨rfl, rfl⟩ | ⟨hn2, hκ⟩
    · rw [zero_mul, zero_mul, zero_add, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
      obtain ⟨k, hk⟩ := card_eq_one.mp (hce i hi)
      have hik : i ≠ k := by
        rintro rfl
        exact notMem_erase i A (hk ▸ mem_singleton_self i)
      have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
      have two := up_two hr h1 B.sq hik hp S (by rw [← hAe]; exact hS)
      rw [count_strip_off, count_strip_off, ← hAe] at two
      have w1 : W {i} = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) {k} := by
        simp only [hW, rest, sdiff_singleton_eq_erase, hk]
      have w0 : W ∅ = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) A := by
        simp only [hW, rest, sdiff_empty]
      rw [← w1, ← w0] at two
      have p := mul_nonneg (hEb i).1 (hW0 {i}).le
      rcases le_total (W ∅ - W {i}/U) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']
        have b1 : (1/r - r + del r 1) * W {i} ≤ W {i}/U := by
          rw [le_div_iff₀ hU]
          have := mul_le_mul_of_nonneg_right hU1 (hW0 {i}).le
          linarith
        have b2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hdn.le hroom.2) (hW0 {i}).le
        linarith
    · refine main_sum hr h1 hA hn2 hp S hS hκ hU hU1 (fun i _ => (hEb i).1) fun i hi => ?_
      have := err_drop (e := e) (η := 13/100) hr h1 hi hp S hS
        (by rw [hce i hi]; linarith [B.half, del_anti hr h1.le hn2]) (by
          have low := err_low (e := e) (η := 13/100) hr h1 hi h0 (fun a => by
            have := ih (A.erase i) (hce i hi) ⟨i, a⟩ (D ∪ S)
            rw [← off_off, ← hm] at this
            exact this)
          simpa only [rest, sdiff_singleton_eq_erase, sdiff_empty] using low)
      rw [hce i hi] at this
      exact this
  have hP : 0 ≤ κ * ((1+r^2)/r * del r n) := by
    have : 0 ≤ κ := by rcases hκ with ⟨-, rfl⟩ | ⟨-, rfl | ⟨-, rfl⟩⟩ <;> norm_num
    positivity
  set A0 := (1-r) + del r (n+1) * room G m A with hA0
  have hA0' : A0 ≤ (1-r) + del r (n+1) := by
    have := mul_le_of_le_one_right hdn1.le hroom.2
    linarith
  have hA00 : 0 ≤ A0 := by have := mul_nonneg hdn1.le hroom.1; linarith
  obtain ⟨x1, x2, x3⟩ := expand hr h1 hp S hS hM.le B.M6 hquot (fun i _ => (hEb i).1) hP hT
    ((by have := mul_le_mul_of_nonneg_right hA0' (by positivity : 0 ≤ r^4); linarith) :
      A0*r^4 - (1-r)^4 ≤ T) main
  rw [← hW, ← hA0] at x1
  rw [← hW] at x2 x3
  set X := poly A (mark S m) W r with hX
  set Y := FreeLabel.count G (off S m) (vac (r/(1-r)) m) A with hY
  set σ := ∑ i ∈ A, mark S m i with hσ
  have hY0 : 0 ≤ Y := (count_pos h0.nonneg (vac_pos hs hp.rows) _).le
  have hc := (count_pos (G := G) hp.nonneg (vac_pos hs hp.rows) A)
  have hX0 : 0 < X := hc.trans_le x2
  have hW00 := hW0 ∅
  -- it is enough to compare with the freed system
  set x := A0 + 13/100*(1-σ) - Y/X with hx
  suffices hxe : x ≤ next G μ e h' γ q y by
    rw [hA]
    rcases le_total (A0 + 13/100*(1-σ) - next G μ e h' γ q y) 0 with h1' | h1'
    · exact (mul_nonpos_of_nonpos_of_nonneg h1' hc.le).trans hY0
    · refine (mul_le_mul_of_nonneg_left x2 h1').trans ?_
      have : A0 + 13/100*(1-σ) - next G μ e h' γ q y ≤ Y/X := by linarith
      exact (le_div_iff₀ hX0).mp this
  have hu (i : R) : mark S m i ≤ mark (nbr G y) μ i := mark_off_le hμ.nonneg _ D i
  have hEμ (i : R) : E i ≤ err (off (nbr G y) μ) e i := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (by rw [hm, hSd, off_comm]; exact off_le (off_nonneg hμ.nonneg _) D _) (he _).1
  have hp0 := pairs_nonneg (A := A) hu0
  have hpm : pairs A (mark S m) ≤ pairs univ (mark (nbr G y) μ) := pairs_mono hu0 hu
  have hsm : ∑ i ∈ A, mark S m i * E i ≤ ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i :=
    (sum_le_sum fun i _ => mul_le_mul (hu i) (hEμ i) (hEb i).1 ((hu0 i).trans (hu i))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ =>
        mul_nonneg ((hu0 i).trans (hu i)) ((hEb i).1.trans (hEμ i)))
  have hx' : x ≤ (1-r) - b + del r (n+1) := by
    have c' := crude B.crude A (strip G S) m (partial_strip hp S) (vac (r/(1-r)) m)
      (vac_ge hr h1 B.le hp) S hS
    rw [count_strip_off, ← hY, ← hσ] at c'
    have e1 : FreeLabel.count (strip G S) m (vac (r/(1-r)) m) A = X := by
      rw [count_isolated, hX, poly, show (fun k => vac (r/(1-r)) m k + mark S m k) =
        fun k => vac (r/(1-r)) (off S m) k + r * mark S m k from funext fun k => by
          simp only [vac_eq hr h1, mass_off]; ring]
      have hW' (B : Finset R) : W B =
          FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A \ B) := by
        rw [hW, rest, count_strip_off]
      simp only [hW']
      exact count_add (strip G S) (vac (r/(1-r)) (off S m)) (fun k => r * mark S m k) A (off S m)
    rw [e1] at c'
    have := (le_div_iff₀ hX0).mpr c'
    linarith
  have hxh : x ≤ h := by linarith [B.h_ge]
  refine le_min (hx'.trans hh) ?_
  have hq0 : 0 ≤ q * pairs univ (mark (nbr G y) μ) := mul_nonneg hq (hp0.trans hpm)
  have hs0 : 0 ≤ ∑ i ∈ A, mark S m i * E i := sum_nonneg fun i _ => mul_nonneg (hu0 i) (hEb i).1
  rcases le_total x 0 with hx0 | hx0
  · have := mul_nonneg B.γ_nonneg (hs0.trans hsm)
    linarith
  -- the quadratic term
  have hc2 : 2 * coeff A (mark S m) W 2 ≤ M^2 * pairs A (mark S m) * W ∅ := by
    rw [coeff_two, pairs, mul_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have a1 := hquot ∅ (empty_subset _) i hi (notMem_empty _)
    have a2 := hquot {i} (by simpa using hi) k (mem_of_mem_erase hk)
      (by simpa using ne_of_mem_erase hk)
    rw [insert_empty_eq] at a1
    have := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a1 hM.le)) (hu0 k)
    linarith
  have hc20 : 0 ≤ coeff A (mark S m) W 2 :=
    coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) 2
  have hquad : quad r A0 (κ * ((1+r^2)/r * del r n)) T M ≤ K := by
    refine le_trans ?_ hKq
    unfold quad
    have : 0 ≤ M^3/60/(1-M/6) := div_nonneg (by positivity) (by linarith [B.M6])
    gcongr
  have hexp := poly_exp (s := A) (u := mark S m) (W := W) (fun i _ => hu0 i) hS
    (fun B _ => (hW0 B).le) hM hquot hr.le
  rw [← hX] at hexp
  have hlow : (1 + r * ∑ i ∈ A, mark S m i * (W {i}/W ∅)) * W ∅ ≤ X := by
    have e1 : coeff A (mark S m) W 1 = ∑ i ∈ A, mark S m i * W {i} := by
      simp [coeff, powersetCard_one]
    have e0 : coeff A (mark S m) W 0 = W ∅ := by simp [coeff]
    have : ∑ j ∈ range 2, coeff A (mark S m) W j * r^j ≤ X := by
      rw [hX, poly_eq]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
        mul_nonneg (coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) j) (by positivity)
    simp only [sum_range_succ, sum_range_zero, e0, e1, pow_zero, pow_one, mul_one, zero_add] at this
    refine le_trans (le_of_eq ?_) this
    rw [add_mul, one_mul, mul_assoc, sum_mul, mul_comm _ r]
    congr 2
    exact sum_congr rfl fun i _ => by field_simp
  set c0 := W ∅ with hc0
  set κ' := 1 - A0 - 13/100 * Real.exp (r*M) with hκ'
  have hgap : h*(r*M) ≤ κ' := by linarith [B.gap]
  have hJ : ∑ i ∈ A, mark S m i * max (c0 - W {i}/U) 0 =
      (∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0) * c0 := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, max_mul_of_nonneg _ _ hW00.le, zero_mul]
    congr 2
    field_simp
  have hEs : ∑ i ∈ A, mark S m i * (E i * W {i}) =
      (∑ i ∈ A, mark S m i * (E i * (W {i}/c0))) * c0 := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by field_simp
  have hJ0 : 0 ≤ ∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0 :=
    sum_nonneg fun i _ => mul_nonneg (hu0 i) (le_max_right _ _)
  rw [hJ, hEs] at x1
  have key : x * (1 + r * ∑ i ∈ A, mark S m i * (W {i}/c0)) ≤ -κ' * (1-σ) +
      K*(M^2/2)*pairs A (mark S m) + r * ∑ i ∈ A, mark S m i * (E i * (W {i}/c0)) -
        κ' * ∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0 := by
    rw [← mul_le_mul_iff_left₀ hW00]
    have y1 : x * (1 + r * ∑ i ∈ A, mark S m i * (W {i}/c0)) * c0 ≤ x * X := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hx0
    have y2 : x * X = A0*X - Y + 13/100*(1-σ)*X := by rw [hx]; field_simp; ring
    have y3 := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 13/100) (sub_nonneg.mpr hS))
    have y4 := (mul_le_mul_of_nonneg_right hquad hc20).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ M^2 * pairs A (mark S m) * c0/2 by linarith) hK)
    have y5 : 0 ≤ (13/100 * Real.exp (r*M)) *
        ((∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0) * c0) := by positivity
    rw [hκ']
    linarith
  have res := close (s := A) (t := fun i => W {i}/c0) (D := E) (κ := κ') (γ := γ) hr hU hUM
    (fun i _ => hu0 i) hS (fun i hi => by
      have a1 := hquot ∅ (empty_subset _) i hi (notMem_empty _)
      rw [insert_empty_eq] at a1
      exact (div_le_iff₀ hW00).mpr a1) (fun i _ => hEb i) hg B.h_nonneg hxh hgap B.γ_ge B.γ_nonneg
      B.γ_le (mul_nonneg (mul_nonneg hK (by positivity)) hp0) key
  refine res.trans (add_le_add (mul_le_mul_of_nonneg_left hsm B.γ_nonneg) ?_)
  have hrU : 0 < 1 + r*U := by positivity
  rw [div_le_iff₀ hrU]
  have z1 := mul_le_mul_of_nonneg_right hQ hp0
  have z2 := mul_le_mul_of_nonneg_right hpm (mul_nonneg hq hrU.le)
  simp only [pairs] at z1 z2 ⊢
  linarith

end Weight

end LossPart

section TotalPart

/-!
## The sum of all errors, and the loss for the total weight
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

/-- Each error is counted at most twice. -/
theorem sum_marks (h : Partial G μ) {e : (Σ r, L r) → ℝ} (he : ∀ v, 0 ≤ e v) :
    ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err μ e i ≤ 2 * ∑ y, μ y * e y := by
  have e1 : ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err μ e i =
      ∑ i, (∑ j, lk G μ j i) * err μ e i := by
    simp only [mul_sum, Fintype.sum_sigma, lk, sum_mul]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  have e2 : 2 * ∑ y, μ y * e y = ∑ i, 2 * err μ e i := by
    rw [Fintype.sum_sigma, mul_sum]; rfl
  rw [e1, e2]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun a _ => mul_nonneg (h.nonneg _) (he _))
  calc ∑ j, lk G μ j i = ∑ j, lk G μ i j := sum_congr rfl fun j _ => lk_symm j i
    _ ≤ mass μ i := by
        rw [← sum_load]
        exact sum_le_sum fun a _ => mul_le_of_le_one_right (h.nonneg _) (load_part_le h univ _)
    _ ≤ 2 := h.rows i

theorem sum_marks_off (h : Partial G μ) {e : (Σ r, L r) → ℝ} (he : ∀ v, 0 ≤ e v) :
    ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i ≤ 2 * ∑ y, μ y * e y :=
  (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (off_le h.nonneg _ _) (he _))
    (mark_nonneg h.nonneg _ i)) (h.nonneg y)).trans (sum_marks h he)

/-- The total spare capacity of the labels. -/
noncomputable def spareMass (G : SimpleGraph (Σ r, L r)) (μ : (Σ r, L r) → ℝ) : ℝ :=
  ∑ y, μ y * (1 - ∑ i, mark (nbr G y) μ i)

/-- The distance from a union of rings: split mass and spare capacity. -/
noncomputable def defect (G : SimpleGraph (Σ r, L r)) (μ : (Σ r, L r) → ℝ) : ℝ :=
  splitMass G μ + 2 * spareMass G μ

theorem spareMass_nonneg (h : Partial G μ) : 0 ≤ spareMass G μ :=
  sum_nonneg fun y _ => mul_nonneg (h.nonneg y) (sub_nonneg.mpr (load_part_le h univ y))

/-- An error at a label counts once, up to the defect. -/
theorem sum_marks_defect (h : Partial G μ) {e : (Σ r, L r) → ℝ} {H : ℝ} (he : ∀ v, 0 ≤ e v)
    (hH : ∀ v, e v ≤ H) :
    ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i ≤
      ∑ y, μ y * e y + H * defect G μ := by
  have hu (y : Σ r, L r) (i : R) : 0 ≤ mark (nbr G y) μ i := mark_nonneg h.nonneg _ i
  have hu1 (y : Σ r, L r) := load_part_le h univ y
  have hu2 (y : Σ r, L r) (i : R) : mark (nbr G y) μ i ≤ 1 :=
    (single_le_sum (fun k _ => hu y k) (mem_univ i)).trans (hu1 y)
  have hc (v u : Σ r, L r) : 0 ≤ conflict G v u := by unfold conflict; split_ifs <;> norm_num
  have cs (v u : Σ r, L r) : conflict G v u = conflict G u v := by
    unfold conflict
    exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
  have hoff (y w : Σ r, L r) : off (nbr G y) μ w = μ w - conflict G y w * μ w := by
    by_cases hw : w ∈ nbr G y
    · rw [off, ite_eq_left hw, show conflict G y w = 1 from ite_eq_left hw]; ring
    · rw [off, ite_eq_right hw, show conflict G y w = 0 from ite_eq_right hw]; ring
  set b : (Σ r, L r) → ℝ := fun w => (1 - ∑ i, mark (nbr G w) μ i) +
    ∑ y, conflict G w y * μ y * (1 - mark (nbr G y) μ w.1) with hb
  have hb0 (w : Σ r, L r) : 0 ≤ b w := add_nonneg (sub_nonneg.mpr (hu1 w))
    (sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hc _ _) (h.nonneg y)) (sub_nonneg.mpr (hu2 y _)))
  have e1 : ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i =
      ∑ w, μ w * e w * ∑ y, μ y * mark (nbr G y) μ w.1 * (1 - conflict G y w) := by
    have (y : Σ r, L r) : μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i =
        ∑ w, μ w * e w * (μ y * mark (nbr G y) μ w.1 * (1 - conflict G y w)) := by
      rw [Fintype.sum_sigma, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [err, mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hoff]; ring
    rw [sum_congr rfl fun y _ => this y, sum_comm]
    exact sum_congr rfl fun w _ => (mul_sum ..).symm
  have e2 (w : Σ r, L r) : ∑ y, μ y * mark (nbr G y) μ w.1 * (1 - conflict G y w) ≤ 1 + b w := by
    have a1 : ∑ y, μ y * mark (nbr G y) μ w.1 ≤ 2 := by
      calc ∑ y, μ y * mark (nbr G y) μ w.1 = ∑ j, lk G μ w.1 j := by
            rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => lk_symm j w.1
        _ ≤ mass μ w.1 := by
            rw [← sum_load]
            exact sum_le_sum fun a _ => mul_le_of_le_one_right (h.nonneg _) (hu1 _)
        _ ≤ 2 := h.rows _
    have a2 : ∑ i, mark (nbr G w) μ i = ∑ y, conflict G w y * μ y := mark_nbr w
    have a3 : ∑ y, μ y * mark (nbr G y) μ w.1 * (1 - conflict G y w) =
        ∑ y, μ y * mark (nbr G y) μ w.1 - ∑ y, conflict G w y * μ y +
          ∑ y, conflict G w y * μ y * (1 - mark (nbr G y) μ w.1) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [cs y w]; ring
    rw [a3, hb]
    simp only [a2]
    linarith
  have e3 : ∑ w, μ w * b w ≤ defect G μ := by
    have a1 : ∑ w, μ w * ∑ y, conflict G w y * μ y * (1 - mark (nbr G y) μ w.1) =
        ∑ y, μ y * ∑ i, mark (nbr G y) μ i * (1 - mark (nbr G y) μ i) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      have : mark (nbr G y) μ i = ∑ a, conflict G y ⟨i, a⟩ * μ ⟨i, a⟩ := by
        refine sum_congr rfl fun a _ => ?_
        by_cases hw : (⟨i, a⟩ : Σ r, L r) ∈ nbr G y
        · rw [ite_eq_left hw, show conflict G y ⟨i, a⟩ = 1 from ite_eq_left hw, one_mul]
        · rw [ite_eq_right hw, show conflict G y ⟨i, a⟩ = 0 from ite_eq_right hw, zero_mul]
      generalize hx : 1 - mark (nbr G y) μ i = x
      rw [this, sum_mul, mul_sum]
      exact sum_congr rfl fun a _ => by rw [cs, ← hx]; ring
    have a2 (y : Σ r, L r) : ∑ i, mark (nbr G y) μ i * (1 - mark (nbr G y) μ i) ≤
        (1 - ∑ i, mark (nbr G y) μ i) + pairs univ (mark (nbr G y) μ) := by
      set u := mark (nbr G y) μ
      have p : pairs univ u = (∑ i, u i)^2 - ∑ i, u i^2 := by
        rw [pairs, sq, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_erase_add univ u (mem_univ i)]; ring
      have q : ∑ i, u i * (1 - u i) = ∑ i, u i - ∑ i, u i^2 := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [p, q]
      nlinarith [sq_nonneg (1 - ∑ i, u i)]
    simp only [hb, mul_add, sum_add_distrib]
    rw [a1]
    have a3 := sum_le_sum fun y (_ : y ∈ univ) => mul_le_mul_of_nonneg_left (a2 y) (h.nonneg y)
    simp only [mul_add, sum_add_distrib] at a3
    unfold defect splitMass spareMass
    linarith
  have hH0 : ∑ w, μ w * e w * b w ≤ H * ∑ w, μ w * b w := by
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have := mul_le_mul_of_nonneg_right (hH w) (mul_nonneg (h.nonneg w) (hb0 w))
    linarith
  rw [e1]
  by_cases hH1 : 0 ≤ H
  · calc _ ≤ ∑ w, μ w * e w * (1 + b w) := sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (e2 w) (mul_nonneg (h.nonneg w) (he w))
      _ = ∑ w, μ w * e w + ∑ w, μ w * e w * b w := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring
      _ ≤ _ := add_le_add_right (hH0.trans (mul_le_mul_of_nonneg_left e3 hH1)) _
  · have : IsEmpty (Σ r, L r) := ⟨fun v => hH1 ((he v).trans (hH v))⟩
    simp [defect, splitMass, spareMass]

theorem splitMass_nonneg (h : Partial G μ) : 0 ≤ splitMass G μ :=
  sum_nonneg fun y _ => mul_nonneg (h.nonneg y) (pairs_nonneg (mark_nonneg h.nonneg _))

theorem defect_nonneg (h : Partial G μ) : 0 ≤ defect G μ :=
  add_nonneg (splitMass_nonneg h) (mul_nonneg zero_le_two (spareMass_nonneg h))

/-- The errors for all numbers of rows. -/
theorem errs {r b M h γ v : ℝ} (B : Base r b M h γ) {q V H : ℕ → ℝ} (hH0 : ∀ n, 0 ≤ H n)
    (hH : ∀ n, 2 ≤ n → (1-r) - b + del r n ≤ H n) (hq : ∀ n, 0 ≤ q n)
    (C1 : Step r M h γ 1 0 (q 1)) (C : ∀ n, 2 ≤ n → Step r M h γ n (H n) (q n))
    (hV1 : q 1 ≤ V 2)
    (hV : ∀ n, 2 ≤ n → 2*γ*V n + q n ≤ V (n+1) ∨ γ*(V n + H n) + q n ≤ V (n+1)) (hv : ∀ n, 2 ≤ n → V n ≤ v)
    (hv0 : 0 ≤ v) (hone : 13/100 ≤ (1-r)*(r - del r 1)) (h13 : 13/100 ≤ r) (hμ : Partial G μ) (n : ℕ) :
    ∃ e : (Σ r, L r) → ℝ, (∀ w, 0 ≤ e w ∧ e w ≤ H n) ∧ (∀ A : Finset R, #A = n → Err G μ r e A) ∧
      ∑ y, μ y * e y ≤ v * defect G μ := by
  have hS : 0 ≤ defect G μ := defect_nonneg hμ
  have hr := B.pos
  have h1 := B.lt
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have pos0 {S D : Set (Σ r, L r)} {A : Finset R} : 0 < FreeLabel.count G (off S (off D μ))
      (vac (r/(1-r)) (off D μ)) A :=
    count_pos (partial_off (partial_off hμ D) S).nonneg (vac_pos hs (partial_off hμ D).rows) A
  match n with
  | 0 =>
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hH0 _⟩, fun A hA y D => ?_, by simpa using mul_nonneg hv0 hS⟩
    obtain rfl := card_eq_zero.mp hA
    simp [room, spare, FreeLabel.count_empty]
    linarith
  | 1 =>
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hH0 _⟩, fun A hA y D => ?_, by simpa using mul_nonneg hv0 hS⟩
    obtain ⟨i, rfl⟩ := card_eq_one.mp hA
    have hp := partial_off hμ D
    have hl : ∑ i ∈ {i}, mark (nbr G y) (off D μ) i ≤ 1 := load_part_le hp {i} y
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (count_pos hp.nonneg (vac_pos hs hp.rows) _).le)
      (up_single hr h1 i G _ hp (nbr G y) hl)
    have := mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hl)
    simp only [card_singleton] at *
    linarith
  | n+2 =>
    have key : ∀ k, 2 ≤ k → ∃ e : (Σ r, L r) → ℝ, (∀ w, 0 ≤ e w ∧ e w ≤ H k) ∧
        (∀ A : Finset R, #A = k → Err G μ r e A) ∧ ∑ y, μ y * e y ≤ V k * defect G μ := by
      have next_le (e : (Σ r, L r) → ℝ) {q' : ℝ} (hq' : 0 ≤ q') (h' : ℝ) :
          ∑ y, μ y * next G μ e h' γ q' y ≤ γ * (∑ y, μ y * ∑ i, mark (nbr G y) μ i *
            err (off (nbr G y) μ) e i) + q' * defect G μ := by
        calc _ ≤ ∑ y, μ y * (γ * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i +
              q' * pairs univ (mark (nbr G y) μ)) := sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (min_le_right _ _) (hμ.nonneg y)
          _ = γ * ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i + q' * splitMass G μ := by
              rw [splitMass, mul_sum, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun y _ => by ring
          _ ≤ _ := by
              have := mul_nonneg hq' (spareMass_nonneg hμ)
              unfold defect
              linarith
      have next_bd {e : (Σ r, L r) → ℝ} (he : ∀ v, 0 ≤ e v) {q' : ℝ} (hq : 0 ≤ q') {h' : ℝ} (hh' : 0 ≤ h')
          (w : Σ r, L r) : 0 ≤ next G μ e h' γ q' w ∧ next G μ e h' γ q' w ≤ h' := by
        refine ⟨le_min hh' (add_nonneg (mul_nonneg B.γ_nonneg (sum_nonneg fun i _ =>
          mul_nonneg (mark_nonneg hμ.nonneg _ _) (sum_nonneg fun a _ =>
            mul_nonneg (off_nonneg hμ.nonneg _ _) (he _))))
          (mul_nonneg hq (pairs_nonneg (mark_nonneg hμ.nonneg _)))), min_le_left _ _⟩
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        refine ⟨next G μ (fun _ => 0) (H 2) γ (q 1), next_bd (fun _ => le_rfl) (hq 1) (hH0 2), fun A hA => ?_, ?_⟩
        · refine err_step B C1 (hH 2 le_rfl) hμ le_rfl (fun _ => ⟨le_rfl, le_rfl⟩) (hq 1) (fun A hA y D => ?_) hA
          obtain ⟨i, rfl⟩ := card_eq_one.mp hA
          have hp := partial_off hμ D
          have hl : ∑ i ∈ {i}, mark (nbr G y) (off D μ) i ≤ 1 := load_part_le hp {i} y
          refine le_trans (mul_le_mul_of_nonneg_right ?_
            (count_pos hp.nonneg (vac_pos hs hp.rows) _).le) (up_single hr h1 i G _ hp (nbr G y) hl)
          have := mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hl)
          simp only [card_singleton] at *
          linarith
        · refine (next_le _ (hq 1) _).trans ?_
          simp only [err, mul_zero, sum_const_zero, zero_add]
          exact mul_le_mul_of_nonneg_right hV1 hS
      | succ k hk ih =>
        obtain ⟨e, he, hE, hsum⟩ := ih
        refine ⟨next G μ e (H (k+1)) γ (q k), next_bd (fun v => (he v).1) (hq k) (hH0 _),
          fun A hA => err_step B (C k hk) (hH (k+1) (by omega)) hμ (hH0 k) he (hq k) hE hA, ?_⟩
        refine (next_le e (hq k) _).trans ?_
        rcases hV k hk with h2 | h2
        · have b1 := mul_le_mul_of_nonneg_left ((sum_marks_off hμ fun v => (he v).1).trans
            (mul_le_mul_of_nonneg_left hsum zero_le_two)) B.γ_nonneg
          have := mul_le_mul_of_nonneg_right h2 hS
          linarith
        · have b1 := mul_le_mul_of_nonneg_left ((sum_marks_defect hμ (fun v => (he v).1)
            fun v => (he v).2).trans (add_le_add_left hsum _)) B.γ_nonneg
          have := mul_le_mul_of_nonneg_right h2 hS
          linarith
    obtain ⟨e, a1, a2, a3⟩ := key (n+2) (by omega)
    exact ⟨e, a1, a2, a3.trans (mul_le_mul_of_nonneg_right (hv _ (by omega)) hS)⟩

/-- The value of one row of the ring. -/
theorem ringOcc_eq {n : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (h1 : r < 1) (hrt : t = r/(1-r)^2) :
    ringOcc (n+1) t = 1 - 1/t * (1/(1/r - r + 2 * del r n)) := by
  obtain ⟨hs, h1', h3, -⟩ := par_spec ht
  set s := par t with hsdef
  have hr' : r = s/(1+s) := by
    have hp : r/(1-r) = s := by
      have a : (r/(1-r)) * (1 + r/(1-r)) = t := by
        have : 1-r ≠ 0 := by linarith
        rw [hrt]; field_simp; ring
      have b : 0 < r/(1-r) := div_pos hr (by linarith)
      nlinarith [mul_pos b hs]
    have : 1-r ≠ 0 := by linarith
    rw [← hp]; field_simp; ring
  rw [ringOcc, ← h3]
  congr 1
  have hd := del_pos hr n
  have hcl := del_closed hr n
  have e1 : 1/r - r = (1+2*s)/(s*(1+s)) := by rw [hr']; field_simp; ring
  have hp : r^(2*(n+1)) = s^(2*(n+1)) / (1+s)^(2*(n+1)) := by rw [hr', div_pow]
  have hZ := ringZ_pos (n := n+1) ht.le
  rw [ringZ, root_eq ht, ← hsdef, add_sub_cancel_left] at *
  set p := s^(2*(n+1)) with hpdef
  set q := (1+s)^(2*(n+1)) with hqdef
  have hq : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hpq : p < q := pow_lt_pow_left₀ (by linarith) hs.le (by omega)
  have hqp : q - p ≠ 0 := by linarith
  have hdel : del r n = (1+2*s)/(s*(1+s)) * (p/(q-p)) := by
    have e2 : 1 - r^2 = r * ((1+2*s)/(s*(1+s))) := by
      rw [← e1]; field_simp
    rw [hp, e2, show 1 - p/q = (q-p)/q by field_simp] at hcl
    have hq' := hq.ne'
    have hcl' : r * (del r n * (q-p)) = r * ((1+2*s)/(s*(1+s)) * p) := by
      have : r * del r n * ((q-p)/q) * q = r * ((1+2*s)/(s*(1+s))) * (p/q) * q := by rw [hcl]
      rw [show r * del r n * ((q-p)/q) * q = r * (del r n * (q-p)) by field_simp,
        show r * ((1+2*s)/(s*(1+s))) * (p/q) * q = r * ((1+2*s)/(s*(1+s)) * p) by
          field_simp] at this
      exact this
    rw [mul_div_assoc', eq_div_iff hqp]
    exact mul_left_cancel₀ hr.ne' hcl'
  have hqp' : q + p ≠ 0 := by positivity
  have e3 : 1/r - r + 2 * del r n = (1+2*s)/(s*(1+s)) * ((q+p)/(q-p)) := by
    rw [e1, hdel]; field_simp; ring
  rw [e3, ← h1']
  field_simp

theorem vac_full (hG : IsSystem G μ) {t r : ℝ} (hr : 0 < r) (h1 : r < 1) (hrt : t = r/(1-r)^2) :
    vac (r/(1-r)) μ = fun _ => 1/t := by
  funext k
  rw [vac_eq hr h1, show mass μ k = 2 from hG.rows k, hrt]
  have : 1-r ≠ 0 := by linarith
  field_simp; ring

/-- **The loss of the total weight.** -/
theorem occ_loss {r b M h γ v t : ℝ} (B : Base r b M h γ) {q V H : ℕ → ℝ} (hH0 : ∀ n, 0 ≤ H n)
    (hH : ∀ n, 2 ≤ n → (1-r) - b + del r n ≤ H n) (hq : ∀ n, 0 ≤ q n)
    (C1 : Step r M h γ 1 0 (q 1)) (C : ∀ n, 2 ≤ n → Step r M h γ n (H n) (q n))
    (hV1 : q 1 ≤ V 2)
    (hV : ∀ n, 2 ≤ n → 2*γ*V n + q n ≤ V (n+1) ∨ γ*(V n + H n) + q n ≤ V (n+1)) (hv : ∀ n, 2 ≤ n → V n ≤ v)
    (hv0 : 0 ≤ v) (hone : 13/100 ≤ (1-r)*(r - del r 1)) (h13 : 13/100 ≤ r) (hG : IsSystem G μ)
    (hR : 3 ≤ Fintype.card R) (hrt : t = r/(1-r)^2) :
    -(1/t * (M/(1/r - r)) * (v * defect G μ)) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hμ := isSystem_partial hG
  have hr := B.pos
  have h1 := B.lt
  have ht : 0 < t := by rw [hrt]; exact div_pos hr (pow_pos (by linarith) 2)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨Fintype.card R - 1, by omega⟩
  obtain ⟨e, he, hE, hsum⟩ := errs B hH0 hH hq C1 C hV1 hV hv hv0 hone h13 hμ n
  have hvac := vac_full hG hr h1 hrt
  have hC0 : 0 < 1/r - r := by
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  have row (i : R) : -(1/t * (M/(1/r - r)) * err μ e i) ≤
      occupancy G μ t i - ringOcc (Fintype.card R) t := by
    have hcard : #((univ : Finset R).erase i) = n := by
      rw [card_erase_of_mem (mem_univ i), card_univ, hn]; rfl
    have hoff : off ∅ μ = μ := by funext v; simp [off]
    have low := err_low (e := e) (η := 13/100) hr h1 (mem_univ i) hμ (fun a => by
      have := hE _ hcard ⟨i, a⟩ ∅
      rwa [hoff] at this)
    obtain ⟨r1, r2⟩ := full_room hG i (card_pos.mp (by rw [hcard]; omega))
    have hquot := crude_quot B.crude (mem_univ i) hμ (vac_ge hr h1 B.le hμ)
    rw [hcard, show mass μ i = 2 from hG.rows i] at low
    rw [hvac] at low hquot
    have hK := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) (univ.erase i)
    have hT := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
    rw [occupancy_eq hG.nonneg ht, hn, ringOcc_eq ht hr h1 hrt]
    set K := FreeLabel.count G μ (fun _ => 1/t) (univ.erase i)
    set T := FreeLabel.count G μ (fun _ => 1/t) univ
    have hd := del_pos hr n
    have hdn : del r n ≤ 13/100 := by
      linarith [B.half, del_anti hr h1.le (show 2 ≤ n by omega), del_pos hr 2]
    have hE0 := (err_le hμ.nonneg hμ.rows (hH0 n) he i).1
    set E := err μ e i
    have low2 : (1/r - r + 2*del r n - E) * K ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
      have g1 := mul_le_mul_of_nonneg_left r1 hd.le
      have g2 := mul_le_mul_of_nonneg_right hdn (sub_nonneg.mpr r2)
      linarith
    have hB : 0 < 1/r - r + 2*del r n := by linarith
    have q1 : K/T ≤ 1/(1/r - r + 2*del r n) + M/(1/r - r) * E := by
      have a1 : K/T ≤ M := (div_le_iff₀ hT).mpr hquot
      have a2 : (1/r - r + 2*del r n) * (K/T) ≤ 1 + E * M := by
        have : (1/r - r + 2*del r n) * (K/T) - E*(K/T) ≤ 1 := by
          rw [← sub_mul, mul_div_assoc', div_le_one hT]; exact low2
        have := mul_le_mul_of_nonneg_left a1 hE0
        linarith
      have a3 : K/T ≤ (1 + E*M)/(1/r - r + 2*del r n) := by
        rw [le_div_iff₀ hB]; linarith
      refine a3.trans ?_
      rw [add_div]
      have : E*M/(1/r - r + 2*del r n) ≤ E*M/(1/r-r) :=
        div_le_div_of_nonneg_left (mul_nonneg hE0 B.crude.M_pos.le) hC0 (by linarith)
      refine (add_le_add_right this _).trans (le_of_eq ?_)
      ring
    have := mul_le_mul_of_nonneg_left q1 (one_div_pos.mpr ht).le
    rw [mul_div_assoc]
    linarith
  refine le_trans ?_ (sum_le_sum fun i _ => row i)
  have hs : ∑ i, err μ e i = ∑ y, μ y * e y := by rw [Fintype.sum_sigma]; rfl
  rw [sum_neg_distrib, ← mul_sum, hs, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hsum (by have := B.crude.M_pos; positivity)

end Weight

end TotalPart
