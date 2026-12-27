import Activity.Polynomial
import Mathlib.Tactic

/-!
# The correction for finite rings, and the polynomial step for it

Here `0 < r ≤ 1/2`, that is, activity `r / (1 - r) ^ 2` at most `2`. In a path of `n` rows, half a
row at the end is hit with probability `r - del r n`. The certificate `margin` is the only place
where the bound `1/2` is needed.
-/

open Finset NTCoeff
namespace Neutral

/-- The correction `r ^ (2n+1) / (1 + r ^ 2 + ... + r ^ (2n))`, by its recursion. -/
noncomputable def del (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => r^2 * del r n / (1 + r * del r n)

theorem del_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < del r n := by
  induction n with
  | zero => exact hr
  | succ n ih => unfold del; positivity

theorem del_rel {r : ℝ} (hr : 0 < r) (n : ℕ) :
    del r (n+1) * (1/r + del r n) = r * del r n := by
  have := del_pos hr n
  have h : 1 + r * del r n ≠ 0 := by positivity
  rw [del]
  field_simp

theorem del_anti {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) : Antitone (del r) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := del_pos hr n
  rw [del, div_le_iff₀ (by positivity)]
  have h2 : r^2 ≤ 1 := pow_le_one₀ hr.le h1
  nlinarith [mul_pos hr this, mul_le_mul_of_nonneg_right h2 this.le, mul_pos (mul_pos hr this) this]

theorem del_one {r : ℝ} (hr : 0 < r) : del r 1 = r^3 / (1+r^2) := by
  simp only [del]
  have : (1 + r*r) ≠ 0 := by positivity
  have : (1 + r^2) ≠ 0 := by positivity
  field_simp

theorem del_two {r : ℝ} (hr : 0 < r) : del r 2 = r^5 / (1+r^2+r^4) := by
  rw [del, del_one hr]
  have : (1 + r^2) ≠ 0 := by positivity
  have : (1 + r^2 + r^4) ≠ 0 := by positivity
  have : 1 + r * (r^3/(1+r^2)) ≠ 0 := by positivity
  field_simp

/-- The closed form, with `r * (1/r - r) = 1 - r ^ 2`. -/
theorem del_closed {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r * del r n * (1 - r^(2*(n+1))) = (1 - r^2) * r^(2*(n+1)) := by
  induction n with
  | zero => simp only [del]; ring
  | succ n ih =>
    have hd := del_pos hr n
    have hp : 1 + r * del r n ≠ 0 := by positivity
    have e : r * del r (n+1) = r^2 * (r * del r n) / (1 + r * del r n) := by rw [del]; ring
    rw [e, div_mul_eq_mul_div, div_eq_iff hp, show 2*(n+1+1) = 2*(n+1)+2 by ring, pow_add]
    set q := r^(2*(n+1))
    linear_combination r^2 * ih

/-- An exact certificate for the terms of degree two and more. -/
theorem margin {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 ≤ (1-r)^2 - ((1-r) + del r 2)*r^2 - 2*(1+r^2)*del r 2
      - (((1-r) + del r 2)*r^3 + (1-r)^3) * (4*r / (3*(4 - 4*r^2 - r))) := by
  have hD : 0 < 4 - 4*r^2 - r := by nlinarith
  have hq : 0 < 1 + r^2 + r^4 := by positivity
  rw [del_two hr]
  have hy : 0 ≤ 1 - 2*r := by linarith
  have e : (1-r)^2 - ((1-r) + r^5/(1+r^2+r^4))*r^2 - 2*(1+r^2)*(r^5/(1+r^2+r^4))
      - (((1-r) + r^5/(1+r^2+r^4))*r^3 + (1-r)^3) * (4*r / (3*(4 - 4*r^2 - r))) =
      (12*(1-2*r)^9 + 185*(r*(1-2*r)^8) + 1250*(r^2*(1-2*r)^7) + 4837*(r^3*(1-2*r)^6)
        + 11747*(r^4*(1-2*r)^5) + 18395*(r^5*(1-2*r)^4) + 18217*(r^6*(1-2*r)^3)
        + 10482*(r^7*(1-2*r)^2) + 2706*(r^8*(1-2*r)) + 44*r^9) /
        ((1+r^2+r^4) * (3*(4 - 4*r^2 - r))) := by
    have hDn := hD.ne'
    have hqn := hq.ne'
    generalize hE : 4 - 4*r^2 - r = E at hDn
    field_simp
    rw [← hE]
    ring
  rw [e]
  positivity

/-- A geometric bound for a part of a sum. -/
theorem geom_part {f : ℕ → ℝ} {q : ℝ} {k : ℕ} (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j, k ≤ j → f (j+1) ≤ q * f j) {N : ℕ} (hN : k ≤ N) :
    (1-q) * ∑ j ∈ Ico k N, f j ≤ f k := by
  have key : (1-q) * ∑ j ∈ Ico k N, f j + f N ≤ f k := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN]
      linarith [h N hN]
  linarith [hf N]

variable {ι : Type*} [DecidableEq ι]

/-- **Polynomial step with the ring correction.** `d'` belongs to one row less than `d`, and `H` is
the spare capacity. The hypothesis `main` is what deleting one row gives. -/
theorem ring_poly {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {r d d' H : ℝ}
    (hr : 0 < r) (h2 : r ≤ 1/2)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hd0' : 0 ≤ d') (hd2 : d ≤ del r 2)
    (hrel : d * (1/r + d') = r * d')
    (main : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) ≤
      2 * ((1+r^2)/r) * del r 2 * coeff s u W 2) :
    ((1-r) + d*H + 2*d*(1 - ∑ i ∈ s, u i)) * poly s u W r ≤ poly s u W (-(1-r)) := by
  set a := 1-r with ha
  set σ := ∑ i ∈ s, u i with hσ
  set c := coeff s u W with hc
  set A0 := a + d*H with hA0
  have ha0 : 0 < a := by linarith
  have hr2 : 0 < 1-r^2 := by nlinarith
  have hL : 0 < r/(1-r^2) := by positivity
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ r/(1-r^2) * c j := contraction hu hm hw hL.le hd j
  have hdel : 0 < del r 2 := del_pos hr 2
  have hdr : 4 * del r 2 ≤ r := by
    rw [del_two hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : r^4 ≤ (1/2)^4 := pow_le_pow_left₀ hr.le h2 4
    nlinarith [mul_le_mul_of_nonneg_left this hr.le, pow_pos hr 3, pow_pos hr 5]
  have hdH : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have hdH0 : 0 ≤ d*H := mul_nonneg hd0 hH
  have hA1 : A0 ≤ a + del r 2 := by linarith
  have hA2 : 0 < 1 - A0 := by linarith
  have hA3 : 1 - A0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  -- the constant and the linear terms
  have e0 : c 0 = W ∅ := by simp [hc, coeff]
  have e1 : c 1 = ∑ i ∈ s, u i * W {i} := by simp [hc, coeff, powersetCard_one]
  have low : -(1-A0) * c 0 + (A0*r + a) * c 1 ≤
      -(1-A0) * (1-σ) * c 0 + 2*(1+r^2) * del r 2 * c 2 := by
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
    have h5 := mul_le_mul_of_nonneg_left main hA2.le
    have h6 : 0 ≤ 2 * ((1+r^2)/r) * del r 2 * c 2 := by have := hc0 2; positivity
    have h7 := mul_le_mul_of_nonneg_right hA3 h6
    have h8 : r * (2 * ((1+r^2)/r) * del r 2 * c 2) = 2*(1+r^2) * del r 2 * c 2 := by
      field_simp
    linarith
  -- the total against the constant term
  have hLr : r/(1-r^2) * r ≤ 1/3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr2]; nlinarith
  have total : poly s u W r ≤ 3/2 * c 0 := by
    have h := geom_part (f := fun j => c j * r^j) (q := 1/3) (k := 0) (N := #s+3)
      (fun j => mul_nonneg (hc0 j) (by positivity)) (fun j _ => by
        have h1 : c (j+1) ≤ r/(1-r^2) * c j := by
          have := hcon j
          nlinarith [hc0 (j+1), mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hc0 (j+1))]
        have hp : 0 < r^j := by positivity
        calc c (j+1) * r^(j+1) ≤ r/(1-r^2) * c j * r^(j+1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (r/(1-r^2) * r) * (c j * r^j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hLr (mul_nonneg (hc0 j) hp.le)) (Nat.zero_le _)
    rw [poly_eq, range_eq_Ico]
    simp only [pow_zero, mul_one] at h
    linarith
  -- the tail
  have hLq : r/(1-r^2) ≤ 2/3 := by rw [div_le_iff₀ hr2]; nlinarith
  have tail : ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c j ≤
      (A0*r^3 + a^3) * (4*r / (3*(4 - 4*r^2 - r)) * c 2) := by
    have hA00 : 0 ≤ A0 := by linarith
    have hD : 0 < 4 - 4*r^2 - r := by nlinarith
    have g := geom_part (f := c) (q := r/(1-r^2)/4) (k := 3) (N := #s+3) hc0 (fun j hj => by
      have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
      have := hcon j
      nlinarith [hc0 (j+1), mul_le_mul_of_nonneg_right hj' (hc0 (j+1))]) (by omega)
    have g3 : 3 * c 3 ≤ r/(1-r^2) * c 2 := by have := hcon 2; norm_num at this; linarith
    have g4 : ∑ j ∈ Ico 3 (#s+3), c j ≤ 4*r / (3*(4 - 4*r^2 - r)) * c 2 := by
      have h1 : 0 < 1 - r/(1-r^2)/4 := by linarith
      rw [← mul_le_mul_iff_right₀ h1]
      refine g.trans ?_
      have : (1 - r/(1-r^2)/4) * (4*r / (3*(4 - 4*r^2 - r)) * c 2) = r/(1-r^2) * c 2 / 3 := by
        have hDn := hD.ne'
        have hrn := hr2.ne'
        have e : 1 - r/(1-r^2)/4 = (4 - 4*r^2 - r) / (4*(1-r^2)) := by
          field_simp
        rw [e]
        generalize 4 - 4*r^2 - r = E at hDn
        generalize 1 - r^2 = F at hrn
        field_simp
      rw [this]; linarith
    calc _ ≤ ∑ j ∈ Ico 3 (#s+3), (A0*r^3 + a^3) * c j := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hc0 j)
          have hj3 := (mem_Ico.mp hj).1
          have h3 : r^j ≤ r^3 := pow_le_pow_of_le_one hr.le hr1 hj3
          have h4 : a^j ≤ a^3 := pow_le_pow_of_le_one ha0.le (by linarith) hj3
          have h5 : -(a^j) ≤ (-a)^j := by
            rw [neg_pow]
            rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith [pow_pos ha0 j]
          have := mul_le_mul_of_nonneg_left h3 hA00
          linarith
      _ = (A0*r^3 + a^3) * ∑ j ∈ Ico 3 (#s+3), c j := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left g4 (by positivity)
  have split : A0 * poly s u W r - poly s u W (-a) = (-(1-A0) * c 0 + (A0*r + a) * c 1) +
      (A0*r^2 - a^2) * c 2 + ∑ j ∈ Ico 3 (#s+3), (A0*r^j - (-a)^j) * c j := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib,
      sum_congr rfl (g := fun j => (A0*r^j - (-a)^j) * c j) fun j _ => by simp only [hc]; ring,
      ← sum_range_add_sum_Ico _ (show 3 ≤ #s+3 by omega)]
    congr 1
    simp only [sum_range_succ, sum_range_zero]
    ring
  have quad : (A0*r^2 - a^2 + 2*(1+r^2) * del r 2 +
      (A0*r^3 + a^3) * (4*r / (3*(4 - 4*r^2 - r)))) * c 2 ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hc0 2)
    have hD : 0 < 4 - 4*r^2 - r := by nlinarith
    have hE : 0 ≤ 4*r / (3*(4 - 4*r^2 - r)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg r)
    have h3 := mul_le_mul_of_nonneg_right hA1 (pow_pos hr 3).le
    have h4 := mul_le_mul_of_nonneg_right (add_le_add_left h3 (a^3)) hE
    have := margin hr h2
    linarith
  have last : 2*d*(1-σ) * poly s u W r ≤ (1-A0)*(1-σ)*c 0 := by
    have h1 : 2*d*(3/2) ≤ 1 - A0 := by linarith
    have h3 : 0 ≤ 1-σ := by linarith
    calc 2*d*(1-σ) * poly s u W r ≤ 2*d*(1-σ) * (3/2 * c 0) :=
          mul_le_mul_of_nonneg_left total (by positivity)
      _ = 2*d*(3/2) * ((1-σ) * c 0) := by ring
      _ ≤ (1-A0) * ((1-σ) * c 0) := mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 (hc0 0))
      _ = _ := by ring
  linarith

end Neutral
