import Mathlib.Tactic

/-!
# A polynomial inequality in three variables

It is used when a row is deleted from a system with exactly three other rows, for `r ≥ 1/2`.
Everything is concave in each `b i` on `[0, u i]` and on `[u i, 1]`, so the vertices decide.
-/

namespace Neutral

/-- A concave quadratic function is nonnegative between two points where it is nonnegative. -/
theorem conc (f : ℝ → ℝ) {A B C p q x : ℝ} (hf : ∀ x, f x = A + B*x - C*x^2) (hC : 0 ≤ C)
    (hpx : p ≤ x) (hxq : x ≤ q) (hp : 0 ≤ f p) (hq : 0 ≤ f q) : 0 ≤ f x := by
  rcases (hpx.trans hxq).eq_or_lt with h | h
  · rwa [le_antisymm (h ▸ hxq) hpx]
  have e : (q-p) * f x = (q-x) * f p + (x-p) * f q + C*((q-p)*((x-p)*(q-x))) := by
    simp only [hf]; ring
  have : 0 ≤ (q-p) * f x := by
    rw [e]
    have h1 := sub_nonneg.mpr hpx
    have h2 := sub_nonneg.mpr hxq
    have h3 := sub_pos.mpr h
    positivity
  exact nonneg_of_mul_nonneg_right this (sub_pos.mpr h)

/-- The constants for the two ranges of `r`. -/
def Par (A B k : ℝ) : Prop :=
  (A = 11/10 ∧ B = 0 ∧ k = 0) ∨ (A = 101/100 ∧ B = 96/1000 ∧ k = 69/1000)

/-- The right side minus the left side. -/
noncomputable def F3 (A B k b1 b2 b3 u1 u2 u3 : ℝ) : ℝ :=
  (A - B*(b1*b2*b3)) * ((151/200 + 49/200*(b1-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3)) -
    (u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3))) - (1+b1-u1)*(max (b2-u2) 0 * max (b3-u3) 0)) +
     u2*(b1*b2*b3*(1 - k + k*((b1-u1)*(b3-u3))) - (1+b2-u2)*(max (b1-u1) 0 * max (b3-u3) 0)) +
     u3*(b1*b2*b3*(1 - k + k*((b1-u1)*(b2-u2))) - (1+b3-u3)*(max (b1-u1) 0 * max (b2-u2) 0)))

theorem F3_swap (A B k b1 b2 b3 u1 u2 u3 : ℝ) :
    F3 A B k b2 b1 b3 u2 u1 u3 = F3 A B k b1 b2 b3 u1 u2 u3 := by unfold F3; ring

theorem F3_rot (A B k b1 b2 b3 u1 u2 u3 : ℝ) :
    F3 A B k b2 b3 b1 u2 u3 u1 = F3 A B k b1 b2 b3 u1 u2 u3 := by unfold F3; ring

theorem nine {u1 u2 u3 : ℝ} (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1) :
    9*(u1*u2*u3) ≤ u2*u3 + u1*u3 + u1*u2 := by
  have p : 0 ≤ u2*u3 + u1*u3 + u1*u2 := by positivity
  nlinarith [mul_nonneg h1 (sq_nonneg (u2-u3)), mul_nonneg h2 (sq_nonneg (u1-u3)),
    mul_nonneg h3 (sq_nonneg (u1-u2)), mul_nonneg p (sub_nonneg.mpr hs)]

variable {A B k b1 b2 b3 u1 u2 u3 : ℝ}

/-- All three below. -/
theorem F3_three (hp : Par A B k) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1)
    (c1 : 0 ≤ b1) (c2 : 0 ≤ b2) (c3 : 0 ≤ b3) (d1 : b1 ≤ u1) (d2 : b2 ≤ u2) (d3 : b3 ≤ u3) :
    0 ≤ F3 A B k b1 b2 b3 u1 u2 u3 := by
  have n := nine h1 h2 h3 hs
  have q0 : 0 ≤ u1*u2*u3 := by positivity
  have P0 : 0 ≤ b1*b2*b3 := by positivity
  have Pq : b1*b2*b3 ≤ u1*u2*u3 := by gcongr
  have q1 : u1*u2*u3 ≤ 1/27 := by
    nlinarith [sq_nonneg (u1-u2), sq_nonneg (u1-u3), sq_nonneg (u2-u3), mul_nonneg h1 h2,
      mul_nonneg h1 h3, mul_nonneg h2 h3]
  have pr {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) (u1 : u ≤ 1)
      (v1 : v ≤ 1) : (x-u)*(y-v) ≤ 1 := by nlinarith
  have hk : 0 ≤ k ∧ k ≤ 1 := by rcases hp with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have t {x : ℝ} (hx : x ≤ 1) : b1*b2*b3*(1-k+k*x) ≤ u1*u2*u3 := by
    have : 1-k+k*x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx hk.1]
    exact (mul_le_of_le_one_right P0 this).trans Pq
  have t1 := mul_le_mul_of_nonneg_left (t (pr c2 c3 d2 d3 (by linarith) (by linarith))) h1
  have t2 := mul_le_mul_of_nonneg_left (t (pr c1 c3 d1 d3 (by linarith) (by linarith))) h2
  have t3 := mul_le_mul_of_nonneg_left (t (pr c1 c2 d1 d2 (by linarith) (by linarith))) h3
  have ts := mul_le_mul_of_nonneg_right hs q0
  have br : 4*(u1*u2*u3) ≤ (151/200 + 49/200*(b1-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3) := by
    nlinarith [mul_nonneg c1 (mul_nonneg h2 h3), mul_nonneg c2 (mul_nonneg h1 h3),
      mul_nonneg c3 (mul_nonneg h1 h2)]
  have hM : 9/10 ≤ A - B*(b1*b2*b3) := by
    rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith
  have := mul_le_mul hM br (by positivity) (by linarith)
  unfold F3
  rw [max_eq_right (sub_nonpos.mpr d1), max_eq_right (sub_nonpos.mpr d2),
    max_eq_right (sub_nonpos.mpr d3)]
  linarith

/-- Two below. -/
theorem F3_two (hp : Par A B k) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1)
    (c1 : 0 ≤ b1) (c2 : 0 ≤ b2) (d1 : b1 ≤ u1) (d2 : b2 ≤ u2) (d3 : u3 ≤ b3) (e3 : b3 ≤ 1) :
    0 ≤ F3 A B k b1 b2 b3 u1 u2 u3 := by
  have hk : 0 ≤ k ∧ k ≤ 1 := by rcases hp with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have c3 : 0 ≤ b3 := h3.trans d3
  have w0 : 0 ≤ u1*u2 := by positivity
  have q0 : 0 ≤ u1*u2*u3 := by positivity
  have w4 : 4*(u1*u2) ≤ u1+u2 := by nlinarith [sq_nonneg (u1-u2)]
  have w5 : u1*u2 ≤ 1/4 := by nlinarith
  have P0 : 0 ≤ b1*b2*b3 := by positivity
  have Pw : b1*b2*b3 ≤ u1*u2*b3 := by gcongr
  have Pw' : u1*u2*b3 ≤ u1*u2 := mul_le_of_le_one_right w0 e3
  have n1 : (b1-u1)*(b3-u3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have n2 : (b2-u2)*(b3-u3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have n3 : (b1-u1)*(b2-u2) ≤ u1*u2 := by nlinarith
  have hM : A - B/4 ≤ A - B*(b1*b2*b3) := by
    rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith
  have br : u1*u2*b3 + 1/2*(u1*u2*u3) ≤ (151/200 + 49/200*(b1-u1))*(u2*u3) +
      (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3) := by
    nlinarith [mul_nonneg c1 (mul_nonneg h2 h3), mul_nonneg c2 (mul_nonneg h1 h3),
      mul_le_mul_of_nonneg_right w4 h3, mul_nonneg w0 (sub_nonneg.mpr e3)]
  have hM0 : 0 ≤ A - B/4 := by rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  have m1 := mul_le_mul hM br (by positivity) (hM0.trans hM)
  have left : u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3)))) +
      u2*(b1*b2*b3*(1 - k + k*((b1-u1)*(b3-u3)))) + u3*(b1*b2*b3*(1 - k + k*((b1-u1)*(b2-u2)))) ≤ u1*u2*b3*(1-k) + k/4*(u1*u2*u3) := by
    have a1 : u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3)))) ≤ u1*(b1*b2*b3*(1-k)) := by
      have := mul_nonneg hk.1 (neg_nonneg.mpr n2)
      gcongr; linarith
    have a2 : u2*(b1*b2*b3*(1 - k + k*((b1-u1)*(b3-u3)))) ≤ u2*(b1*b2*b3*(1-k)) := by
      have := mul_nonneg hk.1 (neg_nonneg.mpr n1)
      gcongr; linarith
    have a3 : u3*(b1*b2*b3*(1 - k + k*((b1-u1)*(b2-u2)))) ≤
        u3*(b1*b2*b3*(1-k)) + k/4*(u1*u2*u3) := by
      have i1 : b1*b2*b3*(k*((b1-u1)*(b2-u2))) ≤ 1/4*(k*(u1*u2)) := by
        have := mul_le_mul_of_nonneg_left n3 hk.1
        have i0 : 0 ≤ (b1-u1)*(b2-u2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        exact mul_le_mul (by linarith) this (mul_nonneg hk.1 i0) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left i1 h3]
    have a4 : (u1+u2+u3)*(b1*b2*b3*(1-k)) ≤ u1*u2*b3*(1-k) := by
      have h0 : 0 ≤ 1-k := by linarith
      have : 0 ≤ b1*b2*b3*(1-k) := by positivity
      exact (mul_le_of_le_one_left this hs).trans (mul_le_mul_of_nonneg_right Pw h0)
    linarith
  have fin : u1*u2*b3*(1-k) + k/4*(u1*u2*u3) ≤ (A - B/4)*(u1*u2*b3 + 1/2*(u1*u2*u3)) := by
    have : 0 ≤ u1*u2*b3 := by positivity
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  unfold F3
  rw [max_eq_right (sub_nonpos.mpr d1), max_eq_right (sub_nonpos.mpr d2)]
  linarith

/-- The vertex with one mark equal to its row. -/
theorem F3_vertex_one (hp : Par A B k) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3)
    (hs : u1+u2+u3 ≤ 1) : (1-k-k*u1)*(u1*(u2+u3)) - (1-k*u1)*(u1*u2*u3) ≤
      (A-B*u1)*(u1*(u2+u3) + 151/200*(u2*u3) - 219/100*(u1*u2*u3)) := by
  have m : 4*(u2*u3) ≤ (1-u1)*(u2+u3) := by nlinarith [sq_nonneg (u2-u3), add_nonneg h2 h3]
  have a0 : 0 ≤ u2+u3 := by positivity
  have w0 : 0 ≤ u2*u3 := by positivity
  have u1' : u1 ≤ 1 := by linarith
  -- a lower bound `g` for the coefficient of `u2 * u3`, and `0 ≤ 4 c u1 + g (1 - u1)`
  have key {c g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ 4*c*u1 + g*(1-u1)) :
      0 ≤ c*(u1*(u2+u3)) + g*(u2*u3) := by
    rcases le_total 0 g with h | h
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left m (neg_nonneg.mpr h), mul_nonneg hg a0]
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have := key (c := 1/10) (g := 8305/10000 - 1409/1000*u1) (by norm_num)
      (by nlinarith [sq_nonneg (u1 - 65/100)])
    nlinarith
  · have := key (c := 53/1000) (g := 7625/10000 - 1284/1000*u1) (by norm_num)
      (by nlinarith [sq_nonneg (u1 - 72/100)])
    have e1 : 0 ≤ (1-u1)*(u1*(u2+u3)) := mul_nonneg (by linarith) (by positivity)
    have e2 : 0 ≤ u1^2*(u2*u3) := by positivity
    have e3 : 0 ≤ u1*(u2*u3) := by positivity
    nlinarith

/-- One below. -/
theorem F3_one (hp : Par A B k) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1)
    (c1 : 0 ≤ b1) (d1 : b1 ≤ u1) (d2 : u2 ≤ b2) (d3 : u3 ≤ b3) (e2 : b2 ≤ 1) (e3 : b3 ≤ 1) :
    0 ≤ F3 A B k b1 b2 b3 u1 u2 u3 := by
  have hk : 0 ≤ k ∧ k ≤ 1 := by rcases hp with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have hB : 0 ≤ B := by rcases hp with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  have hA : 0 ≤ A := by rcases hp with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> norm_num
  -- the bound without the maxima and with the two negative products dropped
  let g : ℝ → ℝ → ℝ → ℝ := fun b1 b2 b3 =>
    (A - B*(b1*b2*b3)) * ((151/200 + 49/200*(b1-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3)) -
    (u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3))) - (1+b1-u1)*((b2-u2)*(b3-u3))) +
     u2*(b1*b2*b3*(1 - k)) + u3*(b1*b2*b3*(1 - k)))
  have hle (b2 b3 : ℝ) (d2 : u2 ≤ b2) (d3 : u3 ≤ b3) {b1 : ℝ} (c1 : 0 ≤ b1) (d1 : b1 ≤ u1) :
      g b1 b2 b3 ≤ F3 A B k b1 b2 b3 u1 u2 u3 := by
    have c2 := h2.trans d2
    have c3 := h3.trans d3
    have n1 : k*((b1-u1)*(b3-u3)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.1
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have n2 : k*((b1-u1)*(b2-u2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.1
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have P0 : 0 ≤ b1*b2*b3 := by positivity
    have a1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2 P0) n1
    have a2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h3 P0) n2
    simp only [g]
    unfold F3
    rw [max_eq_right (sub_nonpos.mpr d1), max_eq_left (sub_nonneg.mpr d2),
      max_eq_left (sub_nonneg.mpr d3)]
    linarith
  have heq (b2 b3 : ℝ) (d2 : u2 ≤ b2) (d3 : u3 ≤ b3) :
      g u1 b2 b3 = F3 A B k u1 b2 b3 u1 u2 u3 := by
    simp only [g]
    unfold F3
    rw [max_eq_left (sub_nonneg.mpr d2), max_eq_left (sub_nonneg.mpr d3), sub_self, max_self]
    ring
  refine le_trans ?_ (hle b2 b3 d2 d3 c1 d1)
  have c2 := h2.trans d2
  have c3 := h3.trans d3
  have o1 : u1 ≤ 1 := by linarith
  have o2 : u2 ≤ 1 := by linarith
  have o3 : u3 ≤ 1 := by linarith
  -- the first variable
  refine conc (fun x => g x b2 b3) (A := g 0 b2 b3)
    (B := g 1 b2 b3 - g 0 b2 b3 + 49/200*(B*(b2*b3)*(u2*u3))) (C := 49/200*(B*(b2*b3)*(u2*u3)))
    (fun x => by simp only [g]; ring) (by positivity) c1 d1 ?_ ?_
  · have n := nine h1 h2 h3 hs
    have m1 : 0 ≤ (b2-u2)*(u1*u3) := mul_nonneg (sub_nonneg.mpr d2) (by positivity)
    have m2 : 0 ≤ (b3-u3)*(u1*u2) := mul_nonneg (sub_nonneg.mpr d3) (by positivity)
    have m3 : 0 ≤ u1*((1-u1)*((b2-u2)*(b3-u3))) := mul_nonneg h1 (mul_nonneg (by linarith)
      (mul_nonneg (sub_nonneg.mpr d2) (sub_nonneg.mpr d3)))
    have m4 : 0 ≤ u1*u2*u3 := by positivity
    have : 0 ≤ (151/200 + 49/200*(0-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3) := by linarith
    have := mul_nonneg hA this
    simp only [g]
    linarith
  -- the second variable
  refine conc (fun x => g u1 x b3) (A := g u1 0 b3)
    (B := g u1 1 b3 - g u1 0 b3 + (49/200*(B*(u1*b3)*(u1*u3)) + k*(u1*(u1*b3*(b3-u3)))))
    (C := 49/200*(B*(u1*b3)*(u1*u3)) + k*(u1*(u1*b3*(b3-u3))))
    (fun x => by simp only [g]; ring)
    (by have := sub_nonneg.mpr d3; have := hk.1; positivity) d2 e2 ?_ ?_
  · rw [heq u2 b3 le_rfl d3]
    exact F3_two hp h1 h2 h3 hs h1 h2 le_rfl le_rfl d3 e3
  -- the third variable
  refine conc (fun x => g u1 1 x) (A := g u1 1 0)
    (B := g u1 1 1 - g u1 1 0 + (49/200*(B*(u1*1)*(u1*u2)) + k*(u1*(u1*1*(1-u2)))))
    (C := 49/200*(B*(u1*1)*(u1*u2)) + k*(u1*(u1*1*(1-u2))))
    (fun x => by simp only [g]; ring)
    (by have := sub_nonneg.mpr o2; have := hk.1; positivity) d3 e3 ?_ ?_
  · rw [heq 1 u3 o2 le_rfl, ← F3_rot, ← F3_rot]
    exact F3_two hp h3 h1 h2 (by linarith) h3 h1 le_rfl le_rfl o2 le_rfl
  · have := F3_vertex_one hp h1 h2 h3 hs
    have sl := mul_nonneg h1 (sub_nonneg.mpr hs)
    have e : g u1 1 1 = (A-B*u1)*(u1*(u2+u3) + 151/200*(u2*u3) - 219/100*(u1*u2*u3)) -
        ((1-k-k*u1)*(u1*(u2+u3)) - (1-k*u1)*(u1*u2*u3)) + u1*(1-(u1+u2+u3)) := by
      simp only [g]; ring
    rw [e]
    linarith

/-- **The inequality in three variables.** -/
theorem F3_nonneg (hp : Par A B k) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 ≤ 1)
    (c1 : 0 ≤ b1) (c2 : 0 ≤ b2) (c3 : 0 ≤ b3) (e1 : b1 ≤ 1) (e2 : b2 ≤ 1) (e3 : b3 ≤ 1) :
    0 ≤ F3 A B k b1 b2 b3 u1 u2 u3 := by
  have hk : 0 ≤ k ∧ k ≤ 1 := by rcases hp with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have hB : 0 ≤ B := by rcases hp with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  have o1 : u1 ≤ 1 := by linarith
  have o2 : u2 ≤ 1 := by linarith
  have o3 : u3 ≤ 1 := by linarith
  rcases le_total b1 u1 with d1 | d1 <;> rcases le_total b2 u2 with d2 | d2 <;>
    rcases le_total b3 u3 with d3 | d3
  · exact F3_three hp h1 h2 h3 hs c1 c2 c3 d1 d2 d3
  · exact F3_two hp h1 h2 h3 hs c1 c2 d1 d2 d3 e3
  · rw [← F3_rot, ← F3_rot]
    exact F3_two hp h3 h1 h2 (by linarith) c3 c1 d3 d1 d2 e2
  · exact F3_one hp h1 h2 h3 hs c1 d1 d2 d3 e2 e3
  · rw [← F3_rot]
    exact F3_two hp h2 h3 h1 (by linarith) c2 c3 d2 d3 d1 e1
  · rw [← F3_rot]
    exact F3_one hp h2 h3 h1 (by linarith) c2 d2 d3 d1 e3 e1
  · rw [← F3_rot, ← F3_rot]
    exact F3_one hp h3 h1 h2 (by linarith) c3 d3 d1 d2 e1 e2
  -- all three above
  let g : ℝ → ℝ → ℝ → ℝ := fun b1 b2 b3 =>
    (A - B*(b1*b2*b3)) * ((151/200 + 49/200*(b1-u1))*(u2*u3) + (151/200 + 49/200*(b2-u2))*(u1*u3) +
      (151/200 + 49/200*(b3-u3))*(u1*u2) - 17/10*(u1*u2*u3)) -
    (u1*(b1*b2*b3*(1 - k + k*((b2-u2)*(b3-u3))) - (1+b1-u1)*((b2-u2)*(b3-u3))) +
     u2*(b1*b2*b3*(1 - k + k*((b1-u1)*(b3-u3))) - (1+b2-u2)*((b1-u1)*(b3-u3))) +
     u3*(b1*b2*b3*(1 - k + k*((b1-u1)*(b2-u2))) - (1+b3-u3)*((b1-u1)*(b2-u2))))
  have heq (b1 b2 b3 : ℝ) (d1 : u1 ≤ b1) (d2 : u2 ≤ b2) (d3 : u3 ≤ b3) :
      F3 A B k b1 b2 b3 u1 u2 u3 = g b1 b2 b3 := by
    simp only [g]
    unfold F3
    rw [max_eq_left (sub_nonneg.mpr d1), max_eq_left (sub_nonneg.mpr d2),
      max_eq_left (sub_nonneg.mpr d3)]
  rw [heq b1 b2 b3 d1 d2 d3]
  have s1 := sub_nonneg.mpr d1
  have s2 := sub_nonneg.mpr d2
  have s3 := sub_nonneg.mpr d3
  have t1 := sub_nonneg.mpr o1
  have t2 := sub_nonneg.mpr o2
  have k0 := hk.1
  refine conc (fun x => g x b2 b3) (A := g 0 b2 b3)
    (B := g 1 b2 b3 - g 0 b2 b3 + (49/200*(B*(b2*b3)*(u2*u3)) +
      k*(b2*b3)*(u2*(b3-u3) + u3*(b2-u2))))
    (C := 49/200*(B*(b2*b3)*(u2*u3)) + k*(b2*b3)*(u2*(b3-u3) + u3*(b2-u2)))
    (fun x => by simp only [g]; ring) (by positivity) d1 e1 ?_ ?_
  · rw [← heq u1 b2 b3 le_rfl d2 d3]
    exact F3_one hp h1 h2 h3 hs h1 le_rfl d2 d3 e2 e3
  refine conc (fun x => g 1 x b3) (A := g 1 0 b3)
    (B := g 1 1 b3 - g 1 0 b3 + (49/200*(B*(1*b3)*(u1*u3)) +
      k*(1*b3)*(u1*(b3-u3) + u3*(1-u1))))
    (C := 49/200*(B*(1*b3)*(u1*u3)) + k*(1*b3)*(u1*(b3-u3) + u3*(1-u1)))
    (fun x => by simp only [g]; ring) (by positivity) d2 e2 ?_ ?_
  · rw [← heq 1 u2 b3 o1 le_rfl d3, ← F3_rot]
    exact F3_one hp h2 h3 h1 (by linarith) h2 le_rfl d3 o1 e3 le_rfl
  refine conc (fun x => g 1 1 x) (A := g 1 1 0)
    (B := g 1 1 1 - g 1 1 0 + (49/200*(B*(1*1)*(u1*u2)) +
      k*(1*1)*(u1*(1-u2) + u2*(1-u1))))
    (C := 49/200*(B*(1*1)*(u1*u2)) + k*(1*1)*(u1*(1-u2) + u2*(1-u1)))
    (fun x => by simp only [g]; ring) (by positivity) d3 e3 ?_ ?_
  · rw [← heq 1 1 u3 o1 o2 le_rfl, ← F3_rot, ← F3_rot]
    exact F3_one hp h3 h1 h2 (by linarith) h3 le_rfl o1 o2 le_rfl le_rfl
  · -- the last vertex
    have n := nine h1 h2 h3 hs
    have q0 : 0 ≤ u1*u2*u3 := by positivity
    have m := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ u2*u3 + u1*u3 + u1*u2 - 2*(u1*u2*u3) by linarith)
    have e : g 1 1 1 = (A-B)*(u2*u3 + u1*u3 + u1*u2 - 487/200*(u1*u2*u3)) -
        ((u1+u2+u3)*(u2*u3 + u1*u3 + u1*u2 - 2*(u1*u2*u3)) -
          k*(2*(u2*u3 + u1*u3 + u1*u2) - 3*(u1*u2*u3))) +
        (1-(u1+u2+u3))*(u1*((1-u2)*(1-u3)) + u2*((1-u1)*(1-u3)) + u3*((1-u1)*(1-u2))) := by
      simp only [g]; ring
    have t3 := sub_nonneg.mpr o3
    have t4 := sub_nonneg.mpr hs
    have l : 0 ≤ (1-(u1+u2+u3))*(u1*((1-u2)*(1-u3)) + u2*((1-u1)*(1-u3)) + u3*((1-u1)*(1-u2))) := by
      positivity
    rw [e]
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith

end Neutral
