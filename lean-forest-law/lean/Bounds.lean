import Link

/-!
# Local estimates for the additive coupling

`f` is the density of the coupling. `Ex_le` bounds the mean of `1-2v` under `f x` by `c + h x / 2`.
`visible_A`, `mean_A` and `hidden_A` are the three inequalities that carry the forest induction for
weights `w ≤ 2/(2-l)` of mean at most one.
-/

namespace Thick
open Finset
open scoped Classical
noncomputable section

namespace Link
variable {X Y : Type*} [Fintype X] [Fintype Y] (L : Link X Y)

lemma sumC (x : X) : ∑ y, L.β y * (1 - L.B x y) = 1 - L.u x := by
  simp only [mul_sub, mul_one, sum_sub_distrib, L.β1]; rfl

lemma swapSum (g : Y → ℝ) :
    ∑ x, L.α x * ∑ y, L.β y * L.B x y * g y = ∑ y, L.β y * L.v y * g y := by
  simp only [Link.v, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

lemma mean_uv : ∑ y, L.β y * L.v y = ∑ x, L.α x * L.u x := by
  have h := L.swapSum fun _ => 1
  simp only [mul_one] at h
  exact h.symm

lemma mean_u_le : ∑ x, L.α x * L.u x ≤ 1 / 2 := by
  calc _ ≤ ∑ x, L.α x * (1 / 2) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (L.u_le x) (L.α0 x)
    _ = 1 / 2 := by rw [← sum_mul, L.α1, one_mul]

/-- the double mean -/
def dbl (g : X → Y → ℝ) : ℝ := ∑ x, ∑ y, L.α x * L.β y * g x y

lemma dbl_mono {g g' : X → Y → ℝ} (h : ∀ x y, g x y ≤ g' x y) : L.dbl g ≤ L.dbl g' :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (L.α0 x) (L.β0 y))

lemma dbl_add (g g' : X → Y → ℝ) : L.dbl (fun x y => g x y + g' x y) = L.dbl g + L.dbl g' := by
  simp only [dbl, mul_add, sum_add_distrib]

lemma dbl_left (p : X → ℝ) (g : X → Y → ℝ) :
    L.dbl (fun x y => p x * g x y) = ∑ x, L.α x * (p x * ∑ y, L.β y * g x y) := by
  simp only [dbl, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma dbl_right (q : Y → ℝ) (g : X → Y → ℝ) :
    L.dbl (fun x y => q y * g x y) = ∑ y, L.β y * (q y * ∑ x, L.α x * g x y) := by
  simp only [dbl, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma dbl_prod (p : X → ℝ) (q : Y → ℝ) :
    L.dbl (fun x y => p x * q y) = (∑ x, L.α x * p x) * ∑ y, L.β y * q y := by
  simp only [dbl, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

namespace Pot
variable {L}
variable (P : L.Pot)

/-- the density of the additive coupling -/
def f (x : X) (y : Y) : ℝ := (1 - L.B x y) * (P.h x + P.z y + P.c)

lemma f_swap (x : X) (y : Y) : P.swap.f y x = P.f x y := by
  change (1 - L.B x y) * (P.z y + P.h x + P.c) = (1 - L.B x y) * (P.h x + P.z y + P.c)
  ring

lemma f0 (x : X) (y : Y) : 0 ≤ P.f x y :=
  mul_nonneg (by linarith [L.B1 x y]) (by linarith [P.h0 x, P.z0 y, P.c0])

lemma f_conflict {x : X} {y : Y} (h : L.C x y) : P.f x y = 0 := by
  have : L.B x y = 1 := ite_eq_left h
  simp [f, this]

lemma f_free {x : X} {y : Y} (h : ¬ L.C x y) : P.f x y = P.h x + P.z y + P.c := by
  have : L.B x y = 0 := ite_eq_right h
  simp [f, this]

lemma row (x : X) : ∑ y, L.β y * P.f x y = 1 := by
  have e : ∀ y, L.β y * P.f x y = (P.h x + P.c) * L.β y - P.h x * (L.β y * L.B x y)
      + L.β y * P.z y - L.β y * L.B x y * (P.z y + P.c) := fun y => by unfold f; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, L.β1, P.sz]
  rw [← P.eh x]
  change (P.h x + P.c) * 1 - P.h x * L.u x + (1 - P.c) - P.h x * (1 - L.u x) = 1
  ring

lemma col (y : Y) : ∑ x, L.α x * P.f x y = 1 := by
  have h := P.swap.row y
  simp only [f_swap] at h
  exact h

lemma c1 : P.c ≤ 1 := by
  have h := sum_nonneg fun x (_ : x ∈ univ) => mul_nonneg (L.α0 x) (P.h0 x)
  rw [P.sh] at h
  linarith

lemma sumCz (x : X) :
    ∑ y, L.β y * (1 - L.B x y) * P.z y = 1 - (P.h x + P.c) * (1 - L.u x) := by
  have h := P.row x
  have e : ∀ y, L.β y * P.f x y = (P.h x + P.c) * (L.β y * (1 - L.B x y))
      + L.β y * (1 - L.B x y) * P.z y := fun y => by unfold f; ring
  simp only [e, sum_add_distrib, ← mul_sum, L.sumC] at h
  linarith

lemma as_le (x : X) : (P.h x + P.c) * (1 - L.u x) ≤ 1 := by
  have h := P.sumCz x
  have h' : 0 ≤ ∑ y, L.β y * (1 - L.B x y) * P.z y := sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (L.β0 y) (by linarith [L.B1 x y])) (P.z0 y)
  linarith

lemma a_le (x : X) : P.h x + P.c ≤ 2 := by
  have h := P.as_le x
  nlinarith [mul_nonneg (add_nonneg (P.h0 x) P.c0) (sub_nonneg.2 (L.u_le x))]

lemma b_le (y : Y) : P.z y + P.c ≤ 2 := P.swap.a_le y

lemma f_le (x : X) (y : Y) : P.f x y ≤ 4 := by
  have h1 := P.a_le x
  have h2 := P.b_le y
  have h3 := P.c0
  have h4 := L.B0 x y
  have h5 := L.B1 x y
  have h6 := P.h0 x
  have h7 := P.z0 y
  unfold f
  nlinarith [mul_nonneg h4 (show 0 ≤ P.h x + P.z y + P.c by linarith)]

lemma hs_le (x : X) : P.h x * (1 - L.u x) ≤ 2 * L.u x := by
  rw [P.eh x]
  change _ ≤ 2 * ∑ y, L.β y * L.B x y
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 := P.b_le y
  have h2 := mul_nonneg (L.β0 y) (L.B0 x y)
  nlinarith

lemma h_le4 (x : X) : P.h x ≤ 4 * L.u x := by
  have h1 := P.hs_le x
  nlinarith [mul_nonneg (P.h0 x) (sub_nonneg.2 (L.u_le x))]

lemma z_le4 (y : Y) : P.z y ≤ 4 * L.v y := P.swap.h_le4 y

lemma h_le (x : X) : P.h x ≤ 2 * (2 - P.c) * L.u x := by
  have h1 := P.hs_le x
  have h2 := P.as_le x
  have hu := L.u_le x
  have hu0 := L.u0 x
  have s0 : 0 < 1 - L.u x := by linarith
  by_contra hc
  push Not at hc
  have h3 := mul_lt_mul_of_pos_right hc s0
  rcases le_total ((2 - P.c) * (1 - L.u x)) 1 with h4 | h4
  · nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * L.u x by linarith) (sub_nonneg.2 h4)]
  · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h4)]

lemma z_le (y : Y) : P.z y ≤ 2 * (2 - P.c) * L.v y := P.swap.h_le y

lemma balance : ∑ x, L.α x * (P.h x * (1 - 2 * L.u x)) + ∑ y, L.β y * (P.z y * (1 - 2 * L.v y))
    = 2 * P.c * ∑ x, L.α x * L.u x := by
  have a1 : ∑ x, L.α x * (P.h x * (1 - L.u x)) = ∑ y, L.β y * L.v y * (P.z y + P.c) := by
    simp only [P.eh]; exact L.swapSum _
  have a2 : ∑ y, L.β y * (P.z y * (1 - L.v y)) = ∑ x, L.α x * L.u x * (P.h x + P.c) := by
    simp only [P.ez]; exact L.swap.swapSum _
  have b1 : ∑ x, L.α x * (P.h x * (1 - 2 * L.u x))
      = ∑ x, L.α x * (P.h x * (1 - L.u x)) - ∑ x, L.α x * L.u x * P.h x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have b2 : ∑ y, L.β y * (P.z y * (1 - 2 * L.v y))
      = ∑ y, L.β y * (P.z y * (1 - L.v y)) - ∑ y, L.β y * L.v y * P.z y := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have b3 : ∑ y, L.β y * L.v y * (P.z y + P.c)
      = ∑ y, L.β y * L.v y * P.z y + (∑ y, L.β y * L.v y) * P.c := by
    rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  have b4 : ∑ x, L.α x * L.u x * (P.h x + P.c)
      = ∑ x, L.α x * L.u x * P.h x + (∑ x, L.α x * L.u x) * P.c := by
    rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [L.mean_uv] at b3
  linarith

/-! ### The mean of `1-2v` under the coupling -/

lemma h_eq (x : X) :
    ∑ y, L.β y * L.B x y * (P.h x + P.c + P.z y) = P.h x := by
  have h := P.eh x
  have e : ∀ y, L.β y * L.B x y * (P.h x + P.c + P.z y)
      = P.h x * (L.β y * L.B x y) + L.β y * L.B x y * (P.z y + P.c) := fun y => by ring
  simp only [e, sum_add_distrib, ← mul_sum]
  rw [← h]
  change P.h x * L.u x + P.h x * (1 - L.u x) = P.h x
  ring

/-- the mean of `1-2v` under the coupling, given `x` -/
def Ex (x : X) : ℝ := ∑ y, L.β y * (P.f x y * (1 - 2 * L.v y))

lemma Ex_le (x : X) : P.Ex x ≤ P.c + P.h x / 2 := by
  set G : Y → ℝ := fun y => P.h x + P.c + P.z y with hG
  have G0 : ∀ y, 0 ≤ G y := fun y => by simp only [hG]; linarith [P.h0 x, P.z0 y, P.c0]
  have key : ∀ x', (P.h x - P.h x') * (1 - 2 * L.u x')
      ≤ P.h x - ∑ y, L.β y * (L.B x y * L.B x' y) * G y := by
    intro x'
    have h1 : ∑ y, L.β y * (L.B x y * L.B x' y) * G y ≤ P.h x := by
      conv_rhs => rw [← P.h_eq x]
      refine sum_le_sum fun y _ => ?_
      have k1 := mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x y)) (G0 y)
      have k2 := L.B1 x' y
      change _ ≤ L.β y * L.B x y * G y
      nlinarith
    have h2 : ∑ y, L.β y * (L.B x y * L.B x' y) ≤ L.u x' := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (L.β0 y)
      nlinarith [L.B0 x' y, L.B1 x y]
    have h3 : ∑ y, L.β y * (L.B x y * L.B x' y) * G y
        - (P.h x - P.h x') * ∑ y, L.β y * (L.B x y * L.B x' y) ≤ P.h x' := by
      conv_rhs => rw [← P.h_eq x']
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun y _ => ?_
      have k1 := mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x' y))
        (show 0 ≤ P.h x' + P.c + P.z y by linarith [P.h0 x', P.z0 y, P.c0])
      have k2 := L.B1 x y
      simp only [hG]
      nlinarith
    have hu := L.u_le x'
    have hu0 := L.u0 x'
    rcases le_total (P.h x') (P.h x) with h4 | h4
    · nlinarith [mul_nonneg (sub_nonneg.2 h4) (show 0 ≤ 2 * L.u x' -
        ∑ y, L.β y * (L.B x y * L.B x' y) by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h4) (show 0 ≤ 1 - 2 * L.u x' by linarith)]
  have s1 := sum_le_sum fun x' (_ : x' ∈ univ) => mul_le_mul_of_nonneg_left (key x') (L.α0 x')
  have s2 : ∑ x', L.α x' * (P.h x - ∑ y, L.β y * (L.B x y * L.B x' y) * G y)
      = P.h x - ∑ y, L.β y * L.B x y * G y * L.v y := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, L.α1, one_mul]
    congr 1
    simp only [Link.v, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x' _ => by ring
  have s3 : ∑ x', L.α x' * ((P.h x - P.h x') * (1 - 2 * L.u x'))
      = P.h x * (1 - 2 * ∑ x', L.α x' * L.u x') - ∑ x', L.α x' * (P.h x' * (1 - 2 * L.u x')) := by
    have : P.h x * (1 - 2 * ∑ x', L.α x' * L.u x')
        = ∑ x', L.α x' * (P.h x * (1 - 2 * L.u x')) := by
      have e : ∀ x', L.α x' * (P.h x * (1 - 2 * L.u x'))
          = P.h x * L.α x' - 2 * P.h x * (L.α x' * L.u x') := fun x' => by ring
      simp only [e, sum_sub_distrib, ← mul_sum, L.α1]; ring
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun x' _ => by ring
  have s4 : ∑ y, L.β y * ((1 - 2 * L.v y) * G y)
      = P.Ex x + ∑ y, L.β y * L.B x y * G y * (1 - 2 * L.v y) := by
    unfold Ex
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [f, hG]; ring
  have s5 : ∑ y, L.β y * ((1 - 2 * L.v y) * G y)
      = (P.h x + P.c) * (1 - 2 * ∑ x', L.α x' * L.u x')
        + ∑ y, L.β y * (P.z y * (1 - 2 * L.v y)) := by
    have e : ∀ y, L.β y * ((1 - 2 * L.v y) * G y) = (P.h x + P.c) * L.β y
        - 2 * (P.h x + P.c) * (L.β y * L.v y) + L.β y * (P.z y * (1 - 2 * L.v y)) := fun y => by
      simp only [hG]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, L.β1, L.mean_uv]; ring
  have s6 : ∑ y, L.β y * L.B x y * G y * (1 - 2 * L.v y)
      = P.h x - 2 * ∑ y, L.β y * L.B x y * G y * L.v y := by
    conv_rhs => rw [← P.h_eq x]
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by simp only [hG]; ring
  have s7 : ∑ y, L.β y * L.B x y * G y * L.v y ≤ P.h x / 2 := by
    conv_rhs => rw [← P.h_eq x]
    rw [sum_div]
    refine sum_le_sum fun y _ => ?_
    have k1 := mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x y)) (G0 y)
    have k2 := L.v_le y
    change _ ≤ L.β y * L.B x y * G y / 2
    nlinarith
  have bal := P.balance
  rw [s2, s3] at s1
  linarith

/-! ### Visible parent -/

lemma scalar_visible {a u : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2) :
    (4 * a ^ 2 / 3 * (1 - u) + (2 * a + 2 - a ^ 2 / 6) * (1 - a * (1 - u))) * (2 - u) ≤ 4 := by
  rcases le_total a 1 with h | h
  · have e : (4 - 3 * u) * (12 * u - (2 - u) * (12 * u * a - (4 - 3 * u) * a ^ 2))
        = (2 - u) * ((4 - 3 * u) * a - 6 * u) ^ 2 + 12 * u * (4 - 9 * u + 3 * u ^ 2) := by ring
    have p1 : 0 ≤ (2 - u) * ((4 - 3 * u) * a - 6 * u) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have p2 : 0 ≤ 12 * u * (4 - 9 * u + 3 * u ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg u])
    have p3 : 0 ≤ 12 * u - (2 - u) * (12 * u * a - (4 - 3 * u) * a ^ 2) := by
      have : 0 ≤ (4 - 3 * u) * (12 * u - (2 - u) * (12 * u * a - (4 - 3 * u) * a ^ 2)) := by
        rw [e]; linarith
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
    have p4 : 0 ≤ (2 - u) * (1 - u) * (a ^ 2 * (1 - a)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith
  · have q1 : 0 ≤ (2 - a) ^ 3 := pow_nonneg (by linarith) 3
    have q2 : 1 ≤ a + a ^ 2 / 3 - a ^ 3 / 12 := by
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 2 - a by linarith), sq_nonneg a]
    have q3 : 2 * u * a - (5 - 4 * u) * a ^ 2 / 6 + (1 - u) * a ^ 3 / 6
        = 2 / 3 - (2 - a) ^ 3 / 12 - (1 - 2 * u) * (a + a ^ 2 / 3 - a ^ 3 / 12) := by ring
    have q4 : 2 * u * a - (5 - 4 * u) * a ^ 2 / 6 + (1 - u) * a ^ 3 / 6 ≤ 2 * u - 1 / 3 := by
      rw [q3]
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * u by linarith) (sub_nonneg.2 q2)]
    have q5 : (4 * a ^ 2 / 3 * (1 - u) + (2 * a + 2 - a ^ 2 / 6) * (1 - a * (1 - u)))
        = 2 + (2 * u * a - (5 - 4 * u) * a ^ 2 / 6 + (1 - u) * a ^ 3 / 6) := by ring
    rw [q5]
    have q6 := mul_le_mul_of_nonneg_right q4 (show 0 ≤ 2 - u by linarith)
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 - 3 * u by linarith)]

lemma secant {a z v Z : ℝ} (z0 : 0 ≤ z) (z2 : z ≤ 2) (hz : z ≤ 4 * v) (Z0 : 0 ≤ Z)
    (hZ : Z * (3 + 2 * v) ≤ 4) :
    (a + z) ^ 2 * Z ≤ 4 * a ^ 2 / 3 + z * (2 * a + 2 - a ^ 2 / 6) := by
  have h1 : Z * (6 + z) ≤ 8 := by nlinarith [mul_nonneg Z0 (sub_nonneg.2 hz)]
  have h2 : (a + z) ^ 2 * Z * (6 + z) ≤ 8 * (a + z) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a + z)) (sub_nonneg.2 h1)]
  have h3 : (4 * a ^ 2 / 3 + z * (2 * a + 2 - a ^ 2 / 6)) * (6 + z) - 8 * (a + z) ^ 2
      = z * (2 - z) * (a - 6) ^ 2 / 6 := by ring
  have h4 : 0 ≤ z * (2 - z) * (a - 6) ^ 2 / 6 := by
    have := mul_nonneg (mul_nonneg z0 (sub_nonneg.2 z2)) (sq_nonneg (a - 6))
    linarith
  exact le_of_mul_le_mul_right (by linarith) (show 0 < 6 + z by linarith)

/-- **Visible parent.** `½ ∫ f² Z ≤ 2/(2-u)` if `Z ≤ 4/(3+2v)`. -/
lemma visible_A {Z : Y → ℝ} (Z0 : ∀ y, 0 ≤ Z y) (Z1 : ∀ y, Z y * (3 + 2 * L.v y) ≤ 4) (x : X) :
    (∑ y, L.β y * (P.f x y ^ 2 * Z y)) / 2 * (2 - L.u x) ≤ 2 := by
  have hu := L.u_le x
  have s : ∑ y, L.β y * (P.f x y ^ 2 * Z y) ≤ 4 * (P.h x + P.c) ^ 2 / 3 * (1 - L.u x)
      + (2 * (P.h x + P.c) + 2 - (P.h x + P.c) ^ 2 / 6) * (1 - (P.h x + P.c) * (1 - L.u x)) := by
    rw [← P.sumCz x, ← L.sumC x, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hC : L.C x y
    · have : L.B x y = 1 := ite_eq_left hC
      rw [P.f_conflict hC, this]; simp
    · have : L.B x y = 0 := ite_eq_right hC
      rw [P.f_free hC, this]
      have h1 := secant (a := P.h x + P.c) (P.z0 y)
        (by linarith [P.z_le4 y, L.v_le y]) (P.z_le4 y) (Z0 y) (Z1 y)
      have h2 := mul_le_mul_of_nonneg_left h1 (L.β0 y)
      calc _ = L.β y * ((P.h x + P.c + P.z y) ^ 2 * Z y) := by ring
        _ ≤ _ := h2
        _ = _ := by ring
  have t := scalar_visible (add_nonneg (P.h0 x) P.c0) (P.a_le x) (L.u0 x) hu
  have := mul_le_mul_of_nonneg_right s (show 0 ≤ 2 - L.u x by linarith)
  linarith

end Pot
end Link
end
end Thick
