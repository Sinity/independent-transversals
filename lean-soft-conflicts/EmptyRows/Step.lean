import EmptyRows.Algebra

/-!
# The polynomial step, and one or two rows

Here `C = l - b` is the empty weight left after all masses of a row are replaced, and
`1 / C` bounds the effect of deleting a row.
-/

open Finset
namespace EmptyRows

variable {u l b : ℝ}

/-- **Polynomial step.** `d'` belongs to one row less than `d`, and `H` is the spare capacity. The
hypothesis `main` is what deleting one row gives. -/
theorem ring_poly {ι : Type*} [DecidableEq ι] (h : Par u l b) {s : Finset ι} {v : ι → ℝ}
    {W : Finset ι → ℝ} {d d' H : ℝ}
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∑ i ∈ s, v i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ 1/(l-b) * W A)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hd0' : 0 ≤ d') (hd2 : d ≤ del l b 2)
    (hrel : d * (l + d') = b * d')
    (main : ∑ i ∈ s, v i * ((l - b + d'*H) * W {i} - W ∅) ≤
      2 * (l+b) * del l b 2 * coeff s v W 2) :
    ((1-b) + d*H + 2*d*(1 - ∑ i ∈ s, v i)) * poly s v W b ≤ poly s v W (-(u-b)) := by
  have hb := h.b_pos
  have hb2 := h.b_half
  have hl := h.l_pos
  have hbl := h.mul
  set a := 1-b with ha
  set g := u-b with hg
  set σ := ∑ i ∈ s, v i with hσ
  set c := coeff s v W with hc
  set A0 := a + d*H with hA0
  have ha0 : 0 < a := by linarith
  have hg0 : 0 ≤ g := by linarith [h.two_b]
  have hg1 : g ≤ 1 := by linarith [h.le]
  have hC : 3/2 ≤ l-b := by linarith [h.two]
  have hC0 : 0 < l-b := by linarith
  have hL : 0 < 1/(l-b) := by positivity
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hv hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ 1/(l-b) * c j := contraction hv hm hw hL.le hd j
  have hdel : 0 < del l b 2 := del_pos h 2
  have hdr : 4 * del l b 2 ≤ b := by
    have h1 := del_anti h (show 1 ≤ 2 by norm_num)
    have h2 := del_one h
    have h3 := del_pos h 1
    nlinarith [h.two]
  have hdH : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have hdH0 : 0 ≤ d*H := mul_nonneg hd0 hH
  have hA1 : A0 ≤ a + del l b 2 := by linarith
  have hA2 : 0 < 1 - A0 := by linarith
  have hA3 : 1 - A0 ≤ b := by linarith
  -- the constant and the linear terms
  have e0 : c 0 = W ∅ := by simp [hc, coeff]
  have e1 : c 1 = ∑ i ∈ s, v i * W {i} := by simp [hc, coeff, powersetCard_one]
  have low : -(1-A0) * c 0 + (A0*b + g) * c 1 ≤
      -(1-A0) * (1-σ) * c 0 + 2*(b*(l+b)) * del l b 2 * c 2 := by
    have h1 : A0*b + g ≤ (1-A0) * (l - b + d'*H) := by
      have : (1-A0) * (l - b + d'*H) - (A0*b + g) = d*d'*(H*(1-H)) := by
        simp only [hA0, ha, hg]
        linear_combination (-H)*hrel + hbl
      have := mul_nonneg (mul_nonneg hd0 hd0') (mul_nonneg hH (sub_nonneg.mpr hH1))
      linarith
    have h3 : ∑ i ∈ s, v i * ((l - b + d'*H) * W {i} - W ∅) =
        (l - b + d'*H) * c 1 - σ * c 0 := by
      rw [e0, e1, hσ, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3] at main
    have h4 := mul_le_mul_of_nonneg_right h1 (hc0 1)
    have h5 := mul_le_mul_of_nonneg_left main hA2.le
    have h6 : 0 ≤ 2 * (l+b) * del l b 2 * c 2 := by have := hc0 2; positivity
    have h7 := mul_le_mul_of_nonneg_right hA3 h6
    linarith
  -- the total against the constant term
  have hLb : 1/(l-b) * b ≤ 1/3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0]; linarith
  have total : poly s v W b ≤ 3/2 * c 0 := by
    have h := geom_part (f := fun j => c j * b^j) (q := 1/3) (k := 0) (N := #s+3)
      (fun j => mul_nonneg (hc0 j) (by positivity)) (fun j _ => by
        have h1 : c (j+1) ≤ 1/(l-b) * c j := by
          have := hcon j
          nlinarith [hc0 (j+1), mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hc0 (j+1))]
        have hp : 0 < b^j := by positivity
        calc c (j+1) * b^(j+1) ≤ 1/(l-b) * c j * b^(j+1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1/(l-b) * b) * (c j * b^j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hLb (mul_nonneg (hc0 j) hp.le)) (Nat.zero_le _)
    rw [poly_eq, range_eq_Ico]
    simp only [pow_zero, mul_one] at h
    linarith
  -- the tail
  have hD : 0 < 4*(l-b) - 1 := by linarith
  have tail : ∑ j ∈ Ico 3 (#s+3), (A0*b^j - (-g)^j) * c j ≤
      (A0*b^3 + g^3) * (4 / (3*(4*(l-b) - 1)) * c 2) := by
    have hA00 : 0 ≤ A0 := by linarith
    have g1 := geom_part (f := c) (q := 1/(l-b)/4) (k := 3) (N := #s+3) hc0 (fun j hj => by
      have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
      have := hcon j
      nlinarith [hc0 (j+1), mul_le_mul_of_nonneg_right hj' (hc0 (j+1))]) (by omega)
    have g3 : 3 * c 3 ≤ 1/(l-b) * c 2 := by have := hcon 2; norm_num at this ⊢; linarith
    have g4 : ∑ j ∈ Ico 3 (#s+3), c j ≤ 4 / (3*(4*(l-b) - 1)) * c 2 := by
      have e : 1 - 1/(l-b)/4 = (4*(l-b) - 1) / (4*(l-b)) := by field_simp
      have h1 : 0 < 1 - 1/(l-b)/4 := by rw [e]; positivity
      rw [← mul_le_mul_iff_right₀ h1]
      refine g1.trans ?_
      have : (1 - 1/(l-b)/4) * (4 / (3*(4*(l-b) - 1)) * c 2) = 1/(l-b) * c 2 / 3 := by
        rw [e]
        have hDn := hD.ne'
        have hCn := hC0.ne'
        generalize 4*(l-b) - 1 = E at hDn
        generalize l-b = F at hCn
        field_simp
      rw [this]; linarith
    calc _ ≤ ∑ j ∈ Ico 3 (#s+3), (A0*b^3 + g^3) * c j := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hc0 j)
          have hj3 := (mem_Ico.mp hj).1
          have h3 : b^j ≤ b^3 := pow_le_pow_of_le_one hb.le (by linarith) hj3
          have h4 : g^j ≤ g^3 := pow_le_pow_of_le_one hg0 hg1 hj3
          have h5 : -(g^j) ≤ (-g)^j := by
            rw [neg_pow]
            rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith [pow_nonneg hg0 j]
          have := mul_le_mul_of_nonneg_left h3 hA00
          linarith
      _ = (A0*b^3 + g^3) * ∑ j ∈ Ico 3 (#s+3), c j := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left g4 (by positivity)
  have split : A0 * poly s v W b - poly s v W (-g) = (-(1-A0) * c 0 + (A0*b + g) * c 1) +
      (A0*b^2 - g^2) * c 2 + ∑ j ∈ Ico 3 (#s+3), (A0*b^j - (-g)^j) * c j := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib,
      sum_congr rfl (g := fun j => (A0*b^j - (-g)^j) * c j) fun j _ => by simp only [hc]; ring,
      ← sum_range_add_sum_Ico _ (show 3 ≤ #s+3 by omega)]
    congr 1
    simp only [sum_range_succ, sum_range_zero]
    ring
  have quad : (A0*b^2 - g^2 + 2*(b*(l+b)) * del l b 2 +
      (A0*b^3 + g^3) * (4 / (3*(4*(l-b) - 1)))) * c 2 ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hc0 2)
    have hE : 0 ≤ 4 / (3*(4*(l-b) - 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg b)
    have h3 := mul_le_mul_of_nonneg_right hA1 (pow_pos hb 3).le
    have h4 := mul_le_mul_of_nonneg_right (add_le_add_left h3 (g^3)) hE
    have := margin h
    linarith
  have last : 2*d*(1-σ) * poly s v W b ≤ (1-A0)*(1-σ)*c 0 := by
    have h1 : 2*d*(3/2) ≤ 1 - A0 := by linarith
    have h3 : 0 ≤ 1-σ := by linarith
    calc 2*d*(1-σ) * poly s v W b ≤ 2*d*(1-σ) * (3/2 * c 0) :=
          mul_le_mul_of_nonneg_left total (by positivity)
      _ = 2*d*(3/2) * ((1-σ) * c 0) := by ring
      _ ≤ (1-A0) * ((1-σ) * c 0) := mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 (hc0 0))
      _ = _ := by ring
  linarith

theorem del_one_mul (h : Par u l b) {y : ℝ} (hy : y ≤ 2) : del l b 1 * (l - b + b*y) ≤ b^2 := by
  rw [← del_one h]
  exact mul_le_mul_of_nonneg_left (by nlinarith [h.b_pos]) (del_pos h 1).le

/-- One row with the mass `x`, of which `v` is marked. -/
theorem one_scalar (h : Par u l b) {x v : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) (hv1 : v ≤ 1)
    (hvx : v ≤ x) :
    ((1-b) + del l b 1 * (min 1 (max (x-1) 0) * max (x-1) 0) + 2 * del l b 1 * (1-v)) *
      (l - b + b*x) ≤ l - b + b*x - u*v := by
  have hy := del_one_mul h hx
  have hd := del_pos h 1
  have hb := h.b_pos
  have hq := h.sq_b
  have hN : 0 < l - b + b*x := by nlinarith [h.two, h.b_half]
  set N := l - b + b*x with hNdef
  have hbN : b*N = u - b^2 + b^2*x := by rw [hNdef]; linear_combination h.mul
  set y := del l b 1 * N with hydef
  have hy0 : 0 < y := mul_pos hd hN
  suffices hs : u*v + y * (min 1 (max (x-1) 0) * max (x-1) 0) + 2*y*(1-v) ≤ b*N by
    have : ((1-b) + del l b 1 * (min 1 (max (x-1) 0) * max (x-1) 0) + 2 * del l b 1 * (1-v)) * N =
        N - b*N + y * (min 1 (max (x-1) 0) * max (x-1) 0) + 2*y*(1-v) := by rw [hydef]; ring
    linarith
  rw [hbN]
  have h3 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hv1)
  have h6 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hv1)
  have h7 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hv1)
  rcases le_total x 1 with h' | h'
  · rw [max_eq_right (by linarith), mul_zero, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hvx (sq_nonneg b)]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have h4 : (x-1)*(x-1) ≤ x-1 := by nlinarith
    have h5 : y * ((x-1)*(x-1)) ≤ b^2 * (x-1) := mul_le_mul hy h4 (mul_self_nonneg _) (sq_nonneg b)
    nlinarith

/-- Two rows with the masses `x` and `y` and the total cost `e`. -/
theorem two_scalar (h : Par u l b) {x y e H P : ℝ} (hx0 : 0 ≤ x)
    (hy : y ≤ 2) (hex : e ≤ x) (hexy : e ≤ x*y) (hH0 : 0 ≤ H)
    (hP1 : P ≤ 1) (hPx : P ≤ x) (hH : H ≤ max (x - e + (y-1)) 0 * P) :
    (l - b + del l b 1 * H) * (l - b + b*y) ≤ (l - b + b*x) * (l - b + b*y) - u*e := by
  have hu := h.pos
  obtain ⟨q, hqd⟩ : ∃ q, q = b^2/u := ⟨_, rfl⟩
  have hbq : b^2 = u*q := by rw [hqd]; field_simp
  have hr0 : 0 ≤ q := by rw [hqd]; positivity
  have hq : q ≤ 1/4 := by rw [hqd, div_le_iff₀ hu]; linarith [h.sq_b]
  have hD := mul_le_mul_of_nonneg_right (del_one_mul h hy) hH0
  have hbN : b*(l - b + b*y) = u*(1 + q*(y-1)) := by linear_combination h.mul + (y-1)*hbq
  suffices hs : q*H ≤ x*(1 + q*(y-1)) - e by
    have h1 := mul_le_mul_of_nonneg_left hs hu.le
    have h2 : u*(x*(1 + q*(y-1)) - e) = x*(b*(l - b + b*y)) - u*e := by rw [hbN]; ring
    have h3 : u*(q*H) = b^2*H := by rw [hbq]; ring
    linarith
  have key : H ≤ max (x - e + (y-1)) 0 ∧ H ≤ max (x - e + (y-1)) 0 * P :=
    ⟨hH.trans (mul_le_of_le_one_right (le_max_right _ _) hP1), hH⟩
  rcases le_total 1 y with h | h
  · rw [max_eq_left (by linarith)] at key
    have h3 : H ≤ (x-e) + (y-1)*x := by
      nlinarith [mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr hex),
        mul_le_mul_of_nonneg_left hPx (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hr0, mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hex)]
  · have h3 : x*(1-y) ≤ x-e := by linarith
    have h4 : 0 ≤ x*(1-y) := mul_nonneg hx0 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hex)
    have h6 := mul_le_mul_of_nonneg_right hq h4
    rcases le_total (x - e + (y-1)) 0 with h' | h'
    · rw [max_eq_right h'] at key
      have : H = 0 := le_antisymm key.1 hH0
      rw [this]
      nlinarith
    · rw [max_eq_left h'] at key
      have h7 := mul_le_mul_of_nonneg_left key.1 hr0
      have h8 := mul_nonneg hr0 (sub_nonneg.mpr h)
      nlinarith

end EmptyRows
