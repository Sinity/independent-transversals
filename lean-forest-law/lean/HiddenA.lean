import MeanA

/-!
# Hidden parent

`kernel_split` bounds the quadratic form of a symmetric kernel by a constant and a diagonal part.
`variance` is the contraction of the coupling on functions of mean zero. `hidden_A` is the
inequality for a hidden parent and weights `w ≤ 2/(2-l)` of mean at most one.
-/

namespace Thick
open Finset
open scoped Classical
noncomputable section

namespace Link

lemma cs {ι : Type*} [Fintype ι] {α : ι → ℝ} (α0 : ∀ i, 0 ≤ α i) (f g : ι → ℝ) :
    (∑ i, α i * (f i * g i)) ^ 2 ≤ (∑ i, α i * f i ^ 2) * ∑ i, α i * g i ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (α0 i) (sq_nonneg _))
    (fun i _ => mul_nonneg (α0 i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)

/-- `K ≤ c + (K-c)₊` and `p p' ≤ (p²+p'²)/2`. -/
lemma kernel_split {X : Type*} [Fintype X] {α : X → ℝ} (α0 : ∀ x, 0 ≤ α x)
    {K : X → X → ℝ} (Ks : ∀ x x', K x x' = K x' x) (c : ℝ) {p : X → ℝ} (p0 : ∀ x, 0 ≤ p x) :
    ∑ x, ∑ x', α x * α x' * (p x * p x' * K x x') ≤ c * (∑ x, α x * p x) ^ 2
      + ∑ x, α x * ((∑ x', α x' * max (K x x' - c) 0) * p x ^ 2) := by
  have h : ∀ x x', α x * α x' * (p x * p x' * K x x') ≤ c * ((α x * p x) * (α x' * p x'))
      + (α x * p x ^ 2 * (α x' * max (K x x' - c) 0)) / 2
      + (α x' * p x' ^ 2 * (α x * max (K x' x - c) 0)) / 2 := by
    intro x x'
    rw [← Ks x x']
    have h1 := le_max_left (K x x' - c) 0
    have h2 := le_max_right (K x x' - c) 0
    have h3 := mul_nonneg (α0 x) (α0 x')
    have h4 := mul_nonneg (p0 x) (p0 x')
    have h5 : p x * p x' * K x x' ≤ c * (p x * p x')
        + (p x ^ 2 + p x' ^ 2) / 2 * max (K x x' - c) 0 := by
      have h6 := mul_le_mul_of_nonneg_left h1 h4
      have h7 : p x * p x' * max (K x x' - c) 0 ≤ (p x ^ 2 + p x' ^ 2) / 2 * max (K x x' - c) 0 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p x - p x')]) h2
      linarith
    calc _ ≤ α x * α x' * (c * (p x * p x')
        + (p x ^ 2 + p x' ^ 2) / 2 * max (K x x' - c) 0) := mul_le_mul_of_nonneg_left h5 h3
      _ = _ := by ring
  refine (sum_le_sum fun x _ => sum_le_sum fun x' _ => h x x').trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  have e1 : ∑ x, ∑ x', c * ((α x * p x) * (α x' * p x')) = c * (∑ x, α x * p x) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]
  have e2 : ∑ x, ∑ x', (α x * p x ^ 2 * (α x' * max (K x x' - c) 0)) / 2
      = (∑ x, α x * ((∑ x', α x' * max (K x x' - c) 0) * p x ^ 2)) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_div, ← mul_sum]; ring
  have e3 : ∑ x, ∑ x', (α x' * p x' ^ 2 * (α x * max (K x' x - c) 0)) / 2
      = (∑ x, α x * ((∑ x', α x' * max (K x x' - c) 0) * p x ^ 2)) / 2 := by
    rw [sum_comm]; exact e2
  rw [e1, e2, e3]; ring

variable {X Y : Type*} [Fintype X] [Fintype Y] {L : Link X Y}

namespace Pot
variable (P : L.Pot)

/-- the adjoint of the coupling -/
def adj (p : X → ℝ) (y : Y) : ℝ := ∑ x, L.α x * (P.f x y * p x)

lemma variance (p : X → ℝ) : ∑ y, L.β y * P.adj p y ^ 2
    ≤ P.c * (∑ x, L.α x * p x) ^ 2 + (1 - P.c) * ∑ x, L.α x * p x ^ 2 := by
  set s := ∑ x, L.α x * p x with hs
  set R : Y → ℝ := fun y => ∑ x, L.α x * ((P.f x y - 1) * (p x - s)) with hR
  have a1 : ∀ y, P.adj p y = s + R y := fun y => by
    have e : ∀ x, L.α x * ((P.f x y - 1) * (p x - s)) = L.α x * (P.f x y * p x)
        - s * (L.α x * P.f x y) - L.α x * p x + s * L.α x := fun x => by ring
    simp only [hR, adj, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, P.col, L.α1, ← hs]
    ring
  have a2 : ∑ y, L.β y * R y = 0 := by
    simp only [hR, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have e : ∀ y, L.β y * (L.α x * ((P.f x y - 1) * (p x - s)))
        = L.α x * (p x - s) * (L.β y * P.f x y) - L.α x * (p x - s) * L.β y := fun y => by ring
    simp only [e, sum_sub_distrib, ← mul_sum, P.row, L.β1]; ring
  have a3 : ∑ x, L.α x * (p x - s) ^ 2 = ∑ x, L.α x * p x ^ 2 - s ^ 2 := by
    have e : ∀ x, L.α x * (p x - s) ^ 2 = L.α x * p x ^ 2 - 2 * s * (L.α x * p x)
        + s ^ 2 * L.α x := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, L.α1, ← hs]; ring
  have a4 : ∑ y, L.β y * ∑ x, L.α x * (P.f x y - 1) ^ 2 = 1 - P.c := by
    have e : ∀ y, ∑ x, L.α x * (P.f x y - 1) ^ 2 = ∑ x, L.α x * P.f x y ^ 2 - 1 := fun y => by
      have e' : ∀ x, L.α x * (P.f x y - 1) ^ 2
          = L.α x * P.f x y ^ 2 - 2 * (L.α x * P.f x y) + L.α x := fun x => by ring
      simp only [e', sum_add_distrib, sum_sub_distrib, ← mul_sum, P.col, L.α1]; ring
    have h := P.sumsq
    have h2 := L.dbl_right (fun _ => 1) (fun x y => P.f x y ^ 2)
    simp only [one_mul] at h2
    rw [h2] at h
    simp only [e, mul_sub, mul_one, sum_sub_distrib, L.β1, h]; ring
  have a5 : ∑ y, L.β y * R y ^ 2
      ≤ (1 - P.c) * (∑ x, L.α x * p x ^ 2 - s ^ 2) := by
    rw [← a3, ← a4, sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cs L.α0 _ _) (L.β0 y)
  have a6 : ∑ y, L.β y * P.adj p y ^ 2 = s ^ 2 + ∑ y, L.β y * R y ^ 2 := by
    have e : ∀ y, L.β y * P.adj p y ^ 2
        = s ^ 2 * L.β y + 2 * s * (L.β y * R y) + L.β y * R y ^ 2 := fun y => by
      rw [a1]; ring
    simp only [e, sum_add_distrib, ← mul_sum, L.β1, a2]; ring
  rw [a6]; linarith

/-- the kernel of two copies of a hidden parent with a recorded child of weight `Z` -/
def K (Z : Y → ℝ) (x x' : X) : ℝ := ∑ y, L.β y * (P.f x y * Z y * P.f x' y)

lemma K_symm (Z : Y → ℝ) (x x' : X) : P.K Z x x' = P.K Z x' x :=
  sum_congr rfl fun y _ => by ring

lemma adj_sq (Z : Y → ℝ) (p : X → ℝ) : ∑ y, L.β y * (Z y * P.adj p y ^ 2)
    = ∑ x, ∑ x', L.α x * L.α x' * (p x * p x' * P.K Z x x') := by
  have e : ∀ y, L.β y * (Z y * P.adj p y ^ 2)
      = ∑ x, ∑ x', L.α x * L.α x' * (p x * p x' * (L.β y * (P.f x y * Z y * P.f x' y))) := by
    intro y
    rw [sq, adj, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun x' _ => by ring
  simp only [e, K, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-- the part of the kernel above the constant -/
def excess (Z : Y → ℝ) (x : X) : ℝ := ∑ x', L.α x' * max (P.K Z x x' - P.c) 0

lemma excess0 (Z : Y → ℝ) (x : X) : 0 ≤ P.excess Z x :=
  sum_nonneg fun x' _ => mul_nonneg (L.α0 x') (le_max_right _ _)

lemma hidden_split (Z : Y → ℝ) {p : X → ℝ} (p0 : ∀ x, 0 ≤ p x) :
    ∑ y, L.β y * (Z y * P.adj p y ^ 2) ≤ P.c * (∑ x, L.α x * p x) ^ 2
      + ∑ x, L.α x * (P.excess Z x * p x ^ 2) := by
  rw [P.adj_sq]
  exact kernel_split L.α0 (P.K_symm Z) P.c p0

/-- the mean of `Z` under the coupling, given `x` -/
def mz (Z : Y → ℝ) (x : X) : ℝ := ∑ y, L.β y * (P.f x y * Z y)

lemma mz_mean (Z : Y → ℝ) : ∑ x, L.α x * P.mz Z x = ∑ y, L.β y * Z y := by
  simp only [mz, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x, L.α x * (L.β y * (P.f x y * Z y)) = L.β y * Z y * (L.α x * P.f x y) :=
    fun x => by ring
  simp only [e, ← mul_sum, P.col, mul_one]

lemma K_mean (Z : Y → ℝ) (x : X) : ∑ x', L.α x' * P.K Z x x' = P.mz Z x := by
  simp only [K, mz, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x', L.α x' * (L.β y * (P.f x y * Z y * P.f x' y))
      = L.β y * (P.f x y * Z y) * (L.α x' * P.f x' y) := fun x' => by ring
  simp only [e, ← mul_sum, P.col, mul_one]

lemma c_le_f (x : X) (y : Y) : P.c * (1 - L.B x y) ≤ P.f x y := by
  have := mul_nonneg (show 0 ≤ 1 - L.B x y by linarith [L.B1 x y])
    (add_nonneg (P.h0 x) (P.z0 y))
  unfold f; nlinarith

/-- First bound for the excess. -/
lemma excess_le_div {Z : Y → ℝ} (Z0 : ∀ y, 0 ≤ Z y) (x : X) {μ : ℝ} (μ1 : 1 ≤ μ)
    (hμ : P.mz Z x ≤ μ) : P.excess Z x
      ≤ P.mz Z x - P.c * (∑ y, L.β y * (P.f x y * Z y * (1 - L.v y))) / μ := by
  have μ0 : 0 < μ := by linarith
  set r : X → ℝ := fun x' => ∑ y, L.β y * (P.f x y * Z y * (1 - L.B x' y)) with hr
  have g0 : ∀ y, 0 ≤ P.f x y * Z y := fun y => mul_nonneg (P.f0 x y) (Z0 y)
  have r1 : ∀ x', r x' ≤ P.mz Z x := fun x' => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (by nlinarith [g0 y, L.B0 x' y]) (L.β0 y)
  have r2 : ∀ x', P.c * r x' ≤ P.K Z x x' := fun x' => by
    simp only [hr, K, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (P.c_le_f x' y) (mul_nonneg (L.β0 y) (g0 y))
    linarith
  have r0 : ∀ x', 0 ≤ r x' := fun x' => sum_nonneg fun y _ =>
    mul_nonneg (L.β0 y) (mul_nonneg (g0 y) (by linarith [L.B1 x' y]))
  have r3 : ∑ x', L.α x' * r x' = ∑ y, L.β y * (P.f x y * Z y * (1 - L.v y)) := by
    simp only [hr, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have e : ∀ x', L.α x' * (L.β y * (P.f x y * Z y * (1 - L.B x' y)))
        = L.β y * (P.f x y * Z y) * L.α x' - L.β y * (P.f x y * Z y) * (L.α x' * L.B x' y) :=
      fun x' => by ring
    simp only [e, sum_sub_distrib, ← mul_sum, L.α1]
    change _ - _ * L.v y = _
    ring
  have key : ∀ x', max (P.K Z x x' - P.c) 0 ≤ P.K Z x x' - P.c * r x' / μ := by
    intro x'
    have q1 : P.c * r x' / μ ≤ P.c := by
      rw [div_le_iff₀ μ0]
      exact mul_le_mul_of_nonneg_left ((r1 x').trans hμ) P.c0
    have q2 : P.c * r x' / μ ≤ P.c * r x' :=
      div_le_self (mul_nonneg P.c0 (r0 x')) μ1
    refine max_le (by linarith) (by linarith [r2 x'])
  calc P.excess Z x ≤ ∑ x', L.α x' * (P.K Z x x' - P.c * r x' / μ) :=
        sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (key x') (L.α0 x')
    _ = _ := by
        have e : ∀ x', L.α x' * (P.K Z x x' - P.c * r x' / μ)
            = L.α x' * P.K Z x x' - P.c / μ * (L.α x' * r x') := fun x' => by ring
        simp only [e, sum_sub_distrib, ← mul_sum, P.K_mean, r3]; ring

/-- Second bound for the excess, from convexity of the positive part. -/
lemma excess_le_pos {Z : Y → ℝ} (x : X) :
    P.excess Z x ≤ ∑ y, L.β y * max (P.f x y * Z y - P.c) 0 := by
  have key : ∀ x', max (P.K Z x x' - P.c) 0
      ≤ ∑ y, L.β y * (P.f x' y * max (P.f x y * Z y - P.c) 0) := by
    intro x'
    refine max_le ?_ (sum_nonneg fun y _ => mul_nonneg (L.β0 y)
      (mul_nonneg (P.f0 x' y) (le_max_right _ _)))
    have e : P.K Z x x' - P.c = ∑ y, L.β y * (P.f x' y * (P.f x y * Z y - P.c)) := by
      have e' : ∀ y, L.β y * (P.f x' y * (P.f x y * Z y - P.c))
          = L.β y * (P.f x y * Z y * P.f x' y) - P.c * (L.β y * P.f x' y) := fun y => by ring
      simp only [e', sum_sub_distrib, ← mul_sum, P.row, mul_one]; rfl
    rw [e]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (P.f0 x' y)) (L.β0 y)
  refine (sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (key x') (L.α0 x')).trans
    (le_of_eq ?_)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x', L.α x' * (L.β y * (P.f x' y * max (P.f x y * Z y - P.c) 0))
      = L.β y * max (P.f x y * Z y - P.c) 0 * (L.α x' * P.f x' y) := fun x' => by ring
  simp only [e, ← mul_sum, P.col, mul_one]

/-! ### The scalar inequality -/

lemma scalar_AB {k c : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2) :
    0 ≤ k * (1 - k ^ 2) + c * (1 - 6 * k - 4 * k ^ 2) ∨
    0 ≤ 2 * (3 + k) * k * (1 - k) - c * (1 - k) * (5 * k + 12) + c ^ 2 * (20 + 7 * k) := by
  have kk : 0 ≤ k * (1 - k ^ 2) := mul_nonneg k0 (by nlinarith)
  rcases le_total k (1 / 5) with h | h
  · left
    have p : 0 ≤ 1 / 2 - 2 * k - 2 * k ^ 2 - k ^ 3 := by
      nlinarith [mul_nonneg k0 (sub_nonneg.2 h), mul_nonneg (mul_nonneg k0 k0) (sub_nonneg.2 h)]
    have e : k * (1 - k ^ 2) + c * (1 - 6 * k - 4 * k ^ 2)
        = (1 - 2 * c) * (k * (1 - k ^ 2)) + 2 * c * (1 / 2 - 2 * k - 2 * k ^ 2 - k ^ 3) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) kk) (mul_nonneg (by linarith) p)
  rcases le_total (1 / 4) k with h' | h'
  · right
    have q : 0 ≤ 81 * k ^ 3 + 423 * k ^ 2 + 504 * k - 144 := by
      nlinarith [pow_nonneg k0 3, mul_nonneg k0 (sub_nonneg.2 h')]
    have e : 4 * (20 + 7 * k) * (2 * (3 + k) * k * (1 - k) - c * (1 - k) * (5 * k + 12)
          + c ^ 2 * (20 + 7 * k))
        = (2 * (20 + 7 * k) * c - (1 - k) * (5 * k + 12)) ^ 2
          + (1 - k) * (81 * k ^ 3 + 423 * k ^ 2 + 504 * k - 144) := by ring
    have : 0 ≤ 4 * (20 + 7 * k) * (2 * (3 + k) * k * (1 - k) - c * (1 - k) * (5 * k + 12)
          + c ^ 2 * (20 + 7 * k)) := by
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) q)
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  · rcases le_total c (14 / 25 - k) with h2 | h2
    · left
      have p : 0 ≤ 14 / 25 - 84 / 25 * k + 94 / 25 * k ^ 2 + 3 * k ^ 3 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg k0 (sub_nonneg.2 h')) (sub_nonneg.2 h), sq_nonneg (k - 1 / 4)]
      have e : (k * (1 - k ^ 2) + c * (1 - 6 * k - 4 * k ^ 2)) * (14 / 25 - k)
          = (14 / 25 - k - c) * (k * (1 - k ^ 2))
            + c * (14 / 25 - 84 / 25 * k + 94 / 25 * k ^ 2 + 3 * k ^ 3) := by ring
      have : 0 ≤ (k * (1 - k ^ 2) + c * (1 - 6 * k - 4 * k ^ 2)) * (14 / 25 - k) := by
        rw [e]; exact add_nonneg (mul_nonneg (by linarith) kk) (mul_nonneg c0 p)
      exact (mul_nonneg_iff_of_pos_right (by linarith)).1 this
    · right
      have e : 2 * (3 + k) * k * (1 - k) - c * (1 - k) * (5 * k + 12) + c ^ 2 * (20 + 7 * k)
          = (-(56 / 125) + 1072 / 625 * k + 99 / 25 * k ^ 2)
            + (c - (14 / 25 - k)) * ((20 + 7 * k) * (c + (14 / 25 - k))
              - (1 - k) * (5 * k + 12)) := by ring
      rw [e]
      refine add_nonneg (by nlinarith) (mul_nonneg (by linarith) ?_)
      have : (20 + 7 * k) * (2 * (14 / 25 - k)) ≤ (20 + 7 * k) * (c + (14 / 25 - k)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith

lemma scalar_hidden {u c h E m d : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2) (c0 : 0 ≤ c)
    (c1 : c ≤ 1 / 2) (hh : h * (1 - u) ≤ 2 * u) (hE : E ≤ c + h / 2)
    (d1 : d ≤ 1 - c * (1 - u) + E / 3) (m1 : m ≤ 1 + E / 3) (small : m ≤ 1 → d ≤ 1 - c / 2)
    (large : 1 ≤ m → m * d ≤ m ^ 2 - 5 * c * m / 2 + 2 * c) : d * (2 - u) ≤ 2 - c := by
  rcases le_total m 1 with hm | hm
  · have := mul_le_mul_of_nonneg_right (small hm) (show 0 ≤ 2 - u by linarith)
    nlinarith
  have s0 : 0 < 1 - u := by linarith
  set k := u / (1 - u) with hk
  have ku : k * (1 - u) = u := div_mul_cancel₀ _ s0.ne'
  have k0 : 0 ≤ k := div_nonneg u0 s0.le
  have k1 : k ≤ 1 := by rw [hk, div_le_one s0]; linarith
  have e1 : (1 - u) * (1 + k) = 1 := by linear_combination ku
  have e2 : (2 - u) * (1 + k) = 2 + k := by linear_combination ku
  have hk2 : h ≤ 2 * k := by
    have : h * (1 - u) ≤ 2 * k * (1 - u) := by nlinarith
    exact le_of_mul_le_mul_right this s0
  set M := 1 + c / 3 + k / 3 with hM
  have hEM : 1 + E / 3 ≤ M := by rw [hM]; linarith
  have M1 : 1 ≤ M := hm.trans (m1.trans hEM)
  rcases scalar_AB k0 k1 c0 c1 with hA | hB
  · -- first bound
    have d2 : d * (1 + k) ≤ M * (1 + k) - c := by
      have : d ≤ M - c * (1 - u) := by linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 1 + k by linarith)
      have e3 : (M - c * (1 - u)) * (1 + k) = M * (1 + k) - c := by linear_combination -c * e1
      linarith
    have d3 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 2 + k by linarith)
    have e4 : (2 - c) * (1 + k) ^ 2 - (2 + k) * (M * (1 + k) - c)
        = (k * (1 - k ^ 2) + c * (1 - 6 * k - 4 * k ^ 2)) / 3 := by rw [hM]; ring
    have d4 : d * (2 - u) * (1 + k) ^ 2 ≤ (2 - c) * (1 + k) ^ 2 := by
      have : d * (2 - u) * (1 + k) ^ 2 = (2 + k) * (d * (1 + k)) := by
        linear_combination d * (1 + k) * e2
      rw [this]; linarith
    exact le_of_mul_le_mul_right d4 (by positivity)
  · -- second bound
    have mM : m ≤ M := m1.trans hEM
    have m0 : 0 < m := by linarith
    have M0 : 0 < M := by linarith
    have d2 : M * d ≤ M ^ 2 - 5 * c * M / 2 + 2 * c := by
      have h1 := mul_le_mul_of_nonneg_left (large hm) M0.le
      have h2 : 0 ≤ (M - m) * (m * M - 2 * c) :=
        mul_nonneg (by linarith) (by nlinarith)
      have h3 : m * (M * d) ≤ m * (M ^ 2 - 5 * c * M / 2 + 2 * c) := by nlinarith
      exact le_of_mul_le_mul_left h3 m0
    have e4 : (2 - c) * (1 + k) * M - (2 + k) * (M ^ 2 - 5 * c * M / 2 + 2 * c)
        = (2 * (3 + k) * k * (1 - k) - c * (1 - k) * (5 * k + 12) + c ^ 2 * (20 + 7 * k)) / 18 := by
      rw [hM]; ring
    have d3 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 2 + k by linarith)
    have d4 : d * (2 - u) * ((1 + k) * M) ≤ (2 - c) * ((1 + k) * M) := by
      have : d * (2 - u) * ((1 + k) * M) = (2 + k) * (M * d) := by
        linear_combination d * M * e2
      rw [this]; linarith
    exact le_of_mul_le_mul_right d4 (by positivity)

/-! ### The hidden parent -/

lemma excess_A {Z : Y → ℝ} (Z0 : ∀ y, 0 ≤ Z y) (Z1 : ∀ y, Z y * (3 + 2 * L.v y) ≤ 4)
    (hc : P.c ≤ 1 / 2) (x : X) :
    P.excess Z x ≤ (1 - P.c / 2) * P.mz Z x ∧ P.excess Z x * (2 - L.u x) ≤ 2 - P.c := by
  have c0 := P.c0
  have m0 : 0 ≤ P.mz Z x :=
    sum_nonneg fun y _ => mul_nonneg (L.β0 y) (mul_nonneg (P.f0 x y) (Z0 y))
  have m43 : P.mz Z x ≤ 4 / 3 := by
    have : ∑ y, L.β y * (P.f x y * Z y) ≤ ∑ y, L.β y * P.f x y * (4 / 3) :=
      sum_le_sum fun y _ => by
        have h1 : Z y ≤ 4 / 3 := by nlinarith [Z1 y, Z0 y, L.v0 y]
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (L.β0 y) (P.f0 x y))
        linarith
    rw [← sum_mul, P.row, one_mul] at this
    exact this
  -- the mean of `(1-v) Z`
  have R1 : P.mz Z x / 2 ≤ ∑ y, L.β y * (P.f x y * Z y * (1 - L.v y)) := by
    unfold mz; rw [sum_div]
    refine sum_le_sum fun y _ => ?_
    have := mul_nonneg (mul_nonneg (L.β0 y) (mul_nonneg (P.f0 x y) (Z0 y)))
      (show 0 ≤ 1 / 2 - L.v y by linarith [L.v_le y])
    linarith
  have R2 : 5 / 2 * P.mz Z x - 2 ≤ ∑ y, L.β y * (P.f x y * Z y * (1 - L.v y)) := by
    have e : 5 / 2 * P.mz Z x - 2 = ∑ y, L.β y * (P.f x y * (5 / 2 * Z y - 2)) := by
      have e' : ∀ y, L.β y * (P.f x y * (5 / 2 * Z y - 2))
          = 5 / 2 * (L.β y * (P.f x y * Z y)) - 2 * (L.β y * P.f x y) := fun y => by ring
      simp only [e', sum_sub_distrib, ← mul_sum, P.row]; unfold mz; ring
    rw [e]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (show 5 / 2 * Z y - 2 ≤ Z y * (1 - L.v y) by
      linarith [Z1 y]) (mul_nonneg (L.β0 y) (P.f0 x y))
    linarith
  have small : P.mz Z x ≤ 1 → P.excess Z x ≤ P.mz Z x - P.c * (P.mz Z x / 2) := fun h => by
    have := P.excess_le_div Z0 x le_rfl h
    rw [div_one] at this
    have := mul_le_mul_of_nonneg_left R1 c0
    linarith
  have large : 1 ≤ P.mz Z x → P.mz Z x * P.excess Z x
      ≤ P.mz Z x ^ 2 - 5 * P.c * P.mz Z x / 2 + 2 * P.c := fun h => by
    have mp : 0 < P.mz Z x := by linarith
    have h1 := P.excess_le_div Z0 x h le_rfl
    have h2 := mul_le_mul_of_nonneg_left h1 mp.le
    have h3 : P.mz Z x * (P.mz Z x
        - P.c * (∑ y, L.β y * (P.f x y * Z y * (1 - L.v y))) / P.mz Z x)
        = P.mz Z x ^ 2 - P.c * ∑ y, L.β y * (P.f x y * Z y * (1 - L.v y)) := by
      field_simp
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left R2 c0
    linarith
  -- the second bound
  have zp : ∀ y, max (P.f x y * Z y - P.c) 0
      ≤ (P.f x y - P.c * (1 - L.B x y)) + P.f x y * (1 - 2 * L.v y) / 3 := by
    intro y
    have h1 := P.c_le_f x y
    have h2 := P.f0 x y
    have h3 : Z y - 1 ≤ (1 - 2 * L.v y) / 3 := by nlinarith [Z1 y, Z0 y, L.v0 y, L.v_le y]
    have h4 : 0 ≤ P.f x y * (1 - 2 * L.v y) := mul_nonneg h2 (by linarith [L.v_le y])
    refine max_le ?_ (by linarith)
    by_cases hC : L.C x y
    · rw [P.f_conflict hC] at *
      have : L.B x y = 1 := ite_eq_left hC
      rw [this]; linarith
    · have : L.B x y = 0 := ite_eq_right hC
      rw [this]
      have := mul_le_mul_of_nonneg_left h3 h2
      linarith
  have d1 : P.excess Z x ≤ 1 - P.c * (1 - L.u x) + P.Ex x / 3 := by
    refine (P.excess_le_pos x).trans ?_
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (zp y) (L.β0 y)).trans (le_of_eq ?_)
    have e : ∀ y, L.β y * ((P.f x y - P.c * (1 - L.B x y)) + P.f x y * (1 - 2 * L.v y) / 3)
        = L.β y * P.f x y - P.c * (L.β y * (1 - L.B x y))
          + 1 / 3 * (L.β y * (P.f x y * (1 - 2 * L.v y))) := fun y => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, P.row, L.sumC]
    unfold Ex; ring
  have m1 : P.mz Z x ≤ 1 + P.Ex x / 3 := by
    have e : 1 + P.Ex x / 3 = ∑ y, L.β y * (P.f x y * (1 + (1 - 2 * L.v y) / 3)) := by
      have e' : ∀ y, L.β y * (P.f x y * (1 + (1 - 2 * L.v y) / 3))
          = L.β y * P.f x y + 1 / 3 * (L.β y * (P.f x y * (1 - 2 * L.v y))) := fun y => by ring
      simp only [e', sum_add_distrib, ← mul_sum, P.row]; unfold Ex; ring
    rw [e]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (P.f0 x y)) (L.β0 y)
    nlinarith [Z1 y, Z0 y, L.v0 y, L.v_le y]
  constructor
  · rcases le_total (P.mz Z x) 1 with h | h
    · linarith [small h]
    · have mp : 0 < P.mz Z x := by linarith
      have h1 := large h
      have h2 : 0 ≤ P.c * ((P.mz Z x - 1) * (4 - P.mz Z x)) :=
        mul_nonneg c0 (mul_nonneg (by linarith) (by linarith))
      have h3 : P.mz Z x * P.excess Z x ≤ P.mz Z x * ((1 - P.c / 2) * P.mz Z x) := by nlinarith
      exact le_of_mul_le_mul_left h3 mp
  · refine scalar_hidden (L.u0 x) (L.u_le x) c0 hc (P.hs_le x) (P.Ex_le x) d1 m1
      (fun h => ?_) large
    have := small h
    nlinarith

/-- **Hidden parent.** -/
theorem hidden_A {Z : Y → ℝ} (Z0 : ∀ y, 0 ≤ Z y) (Z1 : ∀ y, Z y * (3 + 2 * L.v y) ≤ 4)
    (Zm : ∑ y, L.β y * Z y ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∀ x, W x * (2 - L.u x) ≤ 2) ∧
      ∑ x, L.α x * W x ≤ 1 ∧ ∀ p : X → ℝ, (∀ x, 0 ≤ p x) →
        (∑ y, L.β y * (Z y * P.adj p y ^ 2)) / 2
          ≤ θ * ((∑ x, L.α x * (W x * p x ^ 2)) / 2) + (1 - θ) * (∑ x, L.α x * p x) ^ 2 := by
  have c0 := P.c0
  have c1 := P.c1
  rcases le_total (1 / 2) P.c with hc | hc
  · refine ⟨4 * (1 - P.c) / 3, by linarith, by linarith, fun _ => 1, fun _ => zero_le_one,
      fun x => by linarith [L.u0 x], by simp [L.α1], fun p _ => ?_⟩
    have h1 : ∑ y, L.β y * (Z y * P.adj p y ^ 2) ≤ 4 / 3 * ∑ y, L.β y * P.adj p y ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have h : Z y ≤ 4 / 3 := by nlinarith [Z1 y, Z0 y, L.v0 y]
      have := mul_le_mul_of_nonneg_right h (mul_nonneg (L.β0 y) (sq_nonneg (P.adj p y)))
      linarith
    have h2 := P.variance p
    simp only [one_mul]
    nlinarith [sq_nonneg (∑ x, L.α x * p x), mul_nonneg (show 0 ≤ P.c - 1 / 2 by linarith)
      (sq_nonneg (∑ x, L.α x * p x))]
  · obtain ⟨Z', b1, b2, b3⟩ := L.swap.raise_cap (W := Z) Z1 Zm
    have Z0' : ∀ y, 0 ≤ Z' y := fun y => (Z0 y).trans (b1 y)
    have t0 : 0 < 1 - P.c / 2 := by linarith
    refine ⟨1 - P.c / 2, t0.le, by linarith, fun x => P.excess Z' x / (1 - P.c / 2),
      fun x => div_nonneg (P.excess0 Z' x) t0.le, fun x => ?_, ?_, fun p p0 => ?_⟩
    · have := (P.excess_A Z0' b2 hc x).2
      rw [div_mul_eq_mul_div, div_le_iff₀ t0]; linarith
    · have h1 : ∑ x, L.α x * (P.excess Z' x / (1 - P.c / 2)) ≤ ∑ x, L.α x * P.mz Z' x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by rw [div_le_iff₀ t0]; linarith [(P.excess_A Z0' b2 hc x).1]) (L.α0 x)
      rw [P.mz_mean] at h1
      exact h1.trans (le_of_eq b3)
    · have h1 : ∑ y, L.β y * (Z y * P.adj p y ^ 2) ≤ ∑ y, L.β y * (Z' y * P.adj p y ^ 2) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (b1 y) (sq_nonneg _)) (L.β0 y)
      have h2 := P.hidden_split Z' p0
      have h3 : (1 - P.c / 2) * ∑ x, L.α x * (P.excess Z' x / (1 - P.c / 2) * p x ^ 2)
          = ∑ x, L.α x * (P.excess Z' x * p x ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have q : P.excess Z' x / (1 - P.c / 2) * (1 - P.c / 2) = P.excess Z' x :=
          div_mul_cancel₀ _ t0.ne'
        linear_combination (L.α x * p x ^ 2) * q
      have h4 : (1 - P.c / 2) * ((∑ x, L.α x * (P.excess Z' x / (1 - P.c / 2) * p x ^ 2)) / 2)
          = (∑ x, L.α x * (P.excess Z' x * p x ^ 2)) / 2 := by rw [← h3]; ring
      rw [h4]
      linarith

end Pot
end Link
end
end Thick
