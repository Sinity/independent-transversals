import Activity.RingThree
import Activity.RingUpper

/-!
# Three rows: scalar part

The estimate for the deletion of one of three rows, and its combination with the inequality in
three variables.
-/

namespace Neutral

/-- The numerical input, multiplied by `r`. -/
theorem num_three {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    ∃ A B k, Par A B k ∧ k ≤ r^4/(1+r^2+r^4) ∧
      (∀ P, 0 ≤ P → P ≤ 1 → r^5*(A-B*P) ≤
        (1+r^2)*((1-r)^2 - ((1-r)+133/10000*P)*r^2)) ∧
      r*(((1-r)+133/10000)*r^3 + (1-r)^3) ≤
        17/10*((1+r^2)*((1-r)^2 - ((1-r)+133/10000)*r^2)) := by
  have hden : 0 < 1+r^2+r^4 := by positivity
  have pows {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 7/100) : 0 ≤ s^2 ∧ s^2 ≤ 7/100*s ∧ 0 ≤ s^3 ∧
      s^3 ≤ 49/10000*s ∧ 0 ≤ s^4 ∧ s^4 ≤ 49/10000*s ∧ 0 ≤ s^5 ∧ s^5 ≤ 49/10000*s := by
    have h2 : s^2 ≤ 7/100*s := by nlinarith
    have h3 : s^3 ≤ 49/10000*s := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
    have h4 : s^4 ≤ 49/10000*s := by nlinarith [pow_nonneg h0 3]
    have h5 : s^5 ≤ 49/10000*s := by nlinarith [pow_nonneg h0 4]
    exact ⟨by positivity, h2, by positivity, h3, by positivity, h4, by positivity, h5⟩
  have affine {A B : ℝ} (h0 : r^5*(A-B*0) ≤ (1+r^2)*((1-r)^2 - ((1-r)+133/10000*0)*r^2))
      (h1 : r^5*(A-B*1) ≤ (1+r^2)*((1-r)^2 - ((1-r)+133/10000*1)*r^2)) (P : ℝ) (p0 : 0 ≤ P)
      (p1 : P ≤ 1) : r^5*(A-B*P) ≤ (1+r^2)*((1-r)^2 - ((1-r)+133/10000*P)*r^2) := by
    have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr p1)
    have := mul_le_mul_of_nonneg_left h1 p0
    linarith
  rcases le_total r (56/100) with h' | h'
  · obtain ⟨s, rfl⟩ : ∃ s, r = 56/100 - s := ⟨56/100-r, by ring⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := pows (s := s) (by linarith) (by linarith)
    exact ⟨11/10, 0, 0, Or.inl ⟨rfl, rfl, rfl⟩, by positivity,
      affine (by ring_nf; linarith) (by ring_nf; linarith), by ring_nf; linarith⟩
  · refine ⟨101/100, 96/1000, 69/1000, Or.inr ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hden]
      have : (56/100)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) h' 2
      nlinarith
    · obtain ⟨s, rfl⟩ : ∃ s, r = 1139/2000 - s := ⟨1139/2000-r, by ring⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := pows (s := s) (by linarith) (by linarith)
      exact ⟨affine (by ring_nf; linarith) (by ring_nf; linarith), by ring_nf; linarith⟩

/-- The left side of the inequality in three variables. -/
noncomputable def Y3 (k b1 b2 b3 u1 u2 u3 : ℝ) : ℝ :=
  u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3))) - (1+b1-u1)*(max (b2-u2) 0 * max (b3-u3) 0)) +
  u2*(b1*b2*b3*(1 - k + k*((b1-u1)*(b3-u3))) - (1+b2-u2)*(max (b1-u1) 0 * max (b3-u3) 0)) +
  u3*(b1*b2*b3*(1 - k + k*((b1-u1)*(b2-u2))) - (1+b3-u3)*(max (b1-u1) 0 * max (b2-u2) 0))

theorem Y3_anti {k k' b1 b2 b3 u1 u2 u3 : ℝ} (hk : k ≤ k') (h1 : 0 ≤ u1) (h2 : 0 ≤ u2)
    (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1) (c1 : 0 ≤ b1) (c2 : 0 ≤ b2) (c3 : 0 ≤ b3)
    (e1 : b1 ≤ 1) (e2 : b2 ≤ 1) (e3 : b3 ≤ 1) :
    Y3 k' b1 b2 b3 u1 u2 u3 ≤ Y3 k b1 b2 b3 u1 u2 u3 := by
  have P0 : 0 ≤ b1*b2*b3 := by positivity
  have pr {x y : ℝ} (a : -1 ≤ x) (b : x ≤ 1) (c : -1 ≤ y) (d : y ≤ 1) : x*y ≤ 1 := by nlinarith
  have t {u x : ℝ} (hu : 0 ≤ u) (hx : x ≤ 1) : 0 ≤ u*(b1*b2*b3)*((k'-k)*(1-x)) :=
    mul_nonneg (mul_nonneg hu P0) (mul_nonneg (by linarith) (by linarith))
  have t1 := t h1 (pr (x := b2-u2) (y := b3-u3) (by linarith) (by linarith) (by linarith)
    (by linarith))
  have t2 := t h2 (pr (x := b1-u1) (y := b3-u3) (by linarith) (by linarith) (by linarith)
    (by linarith))
  have t3 := t h3 (pr (x := b1-u1) (y := b2-u2) (by linarith) (by linarith) (by linarith)
    (by linarith))
  unfold Y3
  linarith

/-- **The terms of degree two and three pay for the loss.** -/
theorem three_final {r d g b1 b2 b3 u1 u2 u3 A0 : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hd0 : 0 ≤ d) (hd : d ≤ 133/10000) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1)
    (c1 : 0 ≤ b1) (c2 : 0 ≤ b2) (c3 : 0 ≤ b3) (e1 : b1 ≤ 1) (e2 : b2 ≤ 1) (e3 : b3 ≤ 1)
    (hA : A0 = (1-r) + d*(g*(b1*b2*b3))) :
    (1-A0)*(r^3*(g*Y3 (r^4/(1+r^2+r^4)) b1 b2 b3 u1 u2 u3)) +
      (A0*r^2 - (1-r)^2)*((1/r+r*(b1-u1))*(u2*u3) + (1/r+r*(b2-u2))*(u1*u3) +
        (1/r+r*(b3-u3))*(u1*u2)) + (A0*r^3+(1-r)^3)*(u1*u2*u3) ≤ 0 := by
  have h0 : 0 < r := by linarith
  obtain ⟨-, q1, -⟩ := upper_sq hr hr1
  obtain ⟨A, B, k, hp, hk, R1, R2⟩ := num_three hr hr1
  have hF := F3_nonneg hp h1 h2 h3 hs c1 c2 c3 e1 e2 e3
  have hY := Y3_anti hk h1 h2 h3 hs c1 c2 c3 e1 e2 e3
  set Y := Y3 (r^4/(1+r^2+r^4)) b1 b2 b3 u1 u2 u3
  set P := b1*b2*b3 with hP
  have P0 : 0 ≤ P := by positivity
  have P1 : P ≤ 1 := by
    have : b1*b2 ≤ 1 := (mul_le_of_le_one_left c2 e1).trans e2
    exact (mul_le_of_le_one_left c3 this).trans e3
  set Br := (151/200 + 49/200*(b1-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3) with hBr
  set q := u1*u2*u3 with hq
  have q0 : 0 ≤ q := by positivity
  have w1 : 0 ≤ u2*u3 := by positivity
  have w2 : 0 ≤ u1*u3 := by positivity
  have w3 : 0 ≤ u1*u2 := by positivity
  have Br0 : 0 ≤ Br := by
    have n := nine h1 h2 h3 hs
    have := mul_nonneg c1 w1
    have := mul_nonneg c2 w2
    have := mul_nonneg c3 w3
    simp only [hBr]
    linarith
  have M0 : 0 ≤ A-B*P := by rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith
  have hYM : Y ≤ (A-B*P)*Br := by
    refine hY.trans ?_
    have : F3 A B k b1 b2 b3 u1 u2 u3 = (A-B*P)*Br - Y3 k b1 b2 b3 u1 u2 u3 := by
      simp only [hP, hBr, hq]; unfold F3 Y3; ring
    linarith
  have gP : 0 ≤ g*P := mul_nonneg hg0 P0
  have gP1 : g*P ≤ P := mul_le_of_le_one_left P0 hg1
  have dg : d*(g*P) ≤ 133/10000*P := mul_le_mul hd gP1 gP (by norm_num)
  have dg0 : 0 ≤ d*(g*P) := mul_nonneg hd0 gP
  have A1 : 0 ≤ 1-A0 := by rw [hA]; linarith
  have A2 : 1-A0 ≤ r := by rw [hA]; linarith
  have A3 : A0 ≤ (1-r)+133/10000 := by rw [hA]; linarith
  -- the first term
  have T1 : (1-A0)*(r^3*(g*Y)) ≤ r^4*((A-B*P)*Br) := by
    have m0 := mul_nonneg M0 Br0
    calc (1-A0)*(r^3*(g*Y)) = r^3*(((1-A0)*g)*Y) := by ring
      _ ≤ r^3*(((1-A0)*g)*((A-B*P)*Br)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYM ?_) (by positivity)
          exact mul_nonneg A1 hg0
      _ ≤ r^3*(r*((A-B*P)*Br)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ m0) (by positivity)
          exact (mul_le_of_le_one_right A1 hg1).trans A2
      _ = _ := by ring
  set K := (1-r)^2 - A0*r^2 with hK
  have K1 : (1-r)^2 - ((1-r)+133/10000*P)*r^2 ≤ K := by
    rw [hK, hA]
    linarith [mul_le_mul_of_nonneg_right dg (sq_nonneg r)]
  have K2 : (1-r)^2 - ((1-r)+133/10000)*r^2 ≤ K := by
    rw [hK]
    linarith [mul_le_mul_of_nonneg_right A3 (sq_nonneg r)]
  have hc : 0 < 1+r^2 := by positivity
  have S1 := (R1 P P0 P1).trans (mul_le_mul_of_nonneg_left K1 hc.le)
  have S2 : r*(A0*r^3+(1-r)^3) ≤ 17/10*((1+r^2)*K) := by
    refine le_trans ?_ (R2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left K2 hc.le)
      (by norm_num)))
    have := mul_le_mul_of_nonneg_right A3 (pow_pos h0 3).le
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have Kc : 0 ≤ (1+r^2)*K := le_trans (mul_nonneg (by positivity) M0) S1
  have K0 : 0 ≤ K := nonneg_of_mul_nonneg_right Kc hc
  -- the quadratic coefficient
  have S3 : (1+r^2)*(Br+17/10*q) ≤ (1+r^2*(b1-u1))*(u2*u3) + (1+r^2*(b2-u2))*(u1*u3) +
      (1+r^2*(b3-u3))*(u1*u2) := by
    have t {x w : ℝ} (hx : x ≤ 1) (hw : 0 ≤ w) :
        (1+r^2)*((151/200+49/200*x)*w) ≤ (1+r^2*x)*w := by
      have : (1+r^2)*(151/200+49/200*x) ≤ 1+r^2*x := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw]
    have t1 := t (x := b1-u1) (by linarith) w1
    have t2 := t (x := b2-u2) (by linarith) w2
    have t3 := t (x := b3-u3) (by linarith) w3
    simp only [hBr]
    linarith
  have S4 := mul_le_mul_of_nonneg_left S3 K0
  have e : r*((1/r+r*(b1-u1))*(u2*u3) + (1/r+r*(b2-u2))*(u1*u3) + (1/r+r*(b3-u3))*(u1*u2)) =
      (1+r^2*(b1-u1))*(u2*u3) + (1+r^2*(b2-u2))*(u1*u3) + (1+r^2*(b3-u3))*(u1*u2) := by
    field_simp
  set S := (1/r+r*(b1-u1))*(u2*u3) + (1/r+r*(b2-u2))*(u1*u3) + (1/r+r*(b3-u3))*(u1*u2)
  rw [← e] at S4
  have T1' := mul_le_mul_of_nonneg_left T1 h0.le
  have S5 := mul_le_mul_of_nonneg_right S1 Br0
  have S6 := mul_le_mul_of_nonneg_right S2 q0
  have fin : r*((1-A0)*(r^3*(g*Y)) + (A0*r^2-(1-r)^2)*S + (A0*r^3+(1-r)^3)*q) ≤ 0 := by
    have : A0*r^2-(1-r)^2 = -K := by rw [hK]; ring
    rw [this]
    linarith
  by_contra hn
  push Not at hn
  exact absurd fin (not_le.mpr (mul_pos h0 hn))

/-- Deleting one of three rows: `K` belongs to the two remaining rows, `T` to all three. -/
theorem row_three_scalar {r K T q l x α β g j P : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : K = 1/r^2 + q + r^2*(α*β)) (hq : q ≤ α+β) (hα : α ≤ 1) (hβ : β ≤ 1)
    (hx0 : 0 ≤ x) (hx : x ≤ 2) (hl : 0 ≤ l) (hP0 : 0 ≤ P) (hPx : P ≤ x)
    (hg : g = min 1 (max j 0)) (hj : j ≤ q + l)
    (a : (1/r-r)*K ≤ T)
    (b : 0 ≤ α → 0 ≤ β → (1/r-r)*K + r^3*(α*β)*(x*min 1 (max q 0) + 2*l) + r*x*max (q-1) 0 ≤ T) :
    del r 2*(g*P)*K - (T - (1/r-r)*K) ≤
      r^3*(g*(P*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4)*(α*β)) - x*(max α 0 * max β 0))) := by
  have hg0 : 0 ≤ g := by rw [hg]; exact le_min zero_le_one (le_max_right _ _)
  have hg1 : g ≤ 1 := by rw [hg]; exact min_le_left _ _
  have hgP : 0 ≤ g*P := mul_nonneg hg0 hP0
  have hd := del_pos hr 2
  have hdr : del r 2 ≤ r := (del_anti hr hr1 (Nat.zero_le 2))
  have e : del r 2*(1/r^2+1+r^2*(α*β)) =
      r^3*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4)*(α*β)) := by
    rw [del_two hr]
    have : (1+r^2+r^4) ≠ 0 := by positivity
    field_simp
    ring
  set θ := r^4/(1+r^2+r^4)
  have main : del r 2*(g*P)*K ≤ r^3*(g*(P*(1-θ+θ*(α*β)))) + del r 2*(g*P)*max (q-1) 0 := by
    have h1 : K ≤ (1/r^2+1+r^2*(α*β)) + max (q-1) 0 := by
      rw [hK]; linarith [le_max_left (q-1) 0]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd.le hgP)
    have h3 : del r 2*(g*P)*((1/r^2+1+r^2*(α*β)) + max (q-1) 0) =
        (g*P)*(del r 2*(1/r^2+1+r^2*(α*β))) + del r 2*(g*P)*max (q-1) 0 := by ring
    rw [h3, e] at h2
    linarith
  by_cases h : 0 ≤ α ∧ 0 ≤ β
  · have hb := b h.1 h.2
    rw [max_eq_left h.1, max_eq_left h.2]
    have hαβ := mul_nonneg h.1 h.2
    have c1 : del r 2*(g*P)*max (q-1) 0 ≤ r*x*max (q-1) 0 := by
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      exact mul_le_mul hdr ((mul_le_of_le_one_left hP0 hg1).trans hPx) hgP hr.le
    have c2 : x*g ≤ x*min 1 (max q 0) + 2*l := by
      have : g ≤ min 1 (max q 0) + l := by
        rw [hg]
        have h1 : max j 0 ≤ max q 0 + l :=
          max_le (hj.trans (by linarith [le_max_left q 0])) (add_nonneg (le_max_right _ _) hl)
        rcases le_total 1 (max q 0) with h' | h'
        · rw [min_eq_left h']; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h']; exact (min_le_right _ _).trans h1
      have h2 := mul_le_mul_of_nonneg_left this hx0
      have h3 := mul_le_mul_of_nonneg_right hx hl
      linarith
    have c3 := mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_pos hr 3).le hαβ)
    linarith
  · have hz : max α 0 * max β 0 = 0 := by
      rcases not_and_or.mp h with h' | h'
      · rw [max_eq_right (by linarith : α ≤ 0), zero_mul]
      · rw [max_eq_right (by linarith : β ≤ 0), mul_zero]
    have hq1 : max (q-1) 0 = 0 := by
      refine max_eq_right ?_
      rcases not_and_or.mp h with h' | h' <;> linarith
    rw [hz, mul_zero, sub_zero]
    rw [hq1, mul_zero, add_zero] at main
    linarith

/-! ### Four rows -/

/-- The two shares of a pair are together at most one. -/
theorem shares {bi bk bl bp ai ak al ap ui uk ul up : ℝ}
    (i0 : 0 ≤ ai) (k0 : 0 ≤ ak) (l0 : 0 ≤ al) (p0 : 0 ≤ ap)
    (i1 : ai ≤ bi) (k1 : ak ≤ bk) (l1 : al ≤ bl) (p1 : ap ≤ bp)
    (i2 : bi ≤ 1) (k2 : bk ≤ 1) (l2 : bl ≤ 1) (p2 : bp ≤ 1)
    (i3 : bi ≤ ai+ui) (k3 : bk ≤ ak+uk) (l3 : bl ≤ al+ul) (p3 : bp ≤ ap+up)
    (hs : ui+uk+ul+up ≤ 1) {X : ℝ} (hX : X = (bl*bp + al*ap + (bl+al)*(bp+ap))/6) :
    max (bi*X - ak*(al*ap)) 0 + max (bk*X - ai*(al*ap)) 0 ≤ 1 := by
  have bi0 := i0.trans i1
  have bk0 := k0.trans k1
  have bl0 := l0.trans l1
  have bp0 := p0.trans p1
  have Y0 : 0 ≤ al*ap := mul_nonneg l0 p0
  have Y1 : al*ap ≤ 1 := (mul_le_of_le_one_left p0 (l1.trans l2)).trans (p1.trans p2)
  have m1 : (bl-al)*bp ≤ ul :=
    (mul_le_of_le_one_right (by linarith) p2).trans (by linarith)
  have m2 : al*(bp-ap) ≤ up :=
    (mul_le_of_le_one_left (by linarith) (l1.trans l2)).trans (by linarith)
  have m3 : (bl-al)*ap ≤ ul :=
    (mul_le_of_le_one_right (by linarith) (p1.trans p2)).trans (by linarith)
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have XY : X - al*ap ≤ (ul+up)/2 := by rw [hX]; linarith
  have XY0 : 0 ≤ X - al*ap := by
    have := mul_nonneg (sub_nonneg.mpr l1) bp0
    have := mul_nonneg l0 (sub_nonneg.mpr p1)
    have := mul_nonneg (sub_nonneg.mpr l1) p0
    rw [hX]; linarith
  have X1 : X ≤ 1 := by
    have := mul_le_of_le_one_left bp0 l2
    have := mul_le_of_le_one_left p0 l2
    have := mul_le_of_le_one_left bp0 (l1.trans l2)
    rw [hX]; linarith
  have one {b a : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (a0 : 0 ≤ a) : b*X - a*(al*ap) ≤ 1 := by
    have := mul_nonneg a0 Y0
    have := (mul_le_of_le_one_left X0 b1).trans X1
    linarith
  have o1 := one bi0 i2 k0
  have o2 := one bk0 k2 i0
  have both : (bi*X - ak*(al*ap)) + (bk*X - ai*(al*ap)) ≤ 1 := by
    have c1 := mul_le_of_le_one_left XY0 i2
    have c2 := mul_le_of_le_one_left XY0 k2
    have c3 : ((bi-ai)+(bk-ak))*(al*ap) ≤ (bi-ai)+(bk-ak) :=
      mul_le_of_le_one_right (by linarith) Y1
    linarith
  rcases max_cases (bi*X - ak*(al*ap)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rcases max_cases (bk*X - ai*(al*ap)) 0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith

end Neutral
