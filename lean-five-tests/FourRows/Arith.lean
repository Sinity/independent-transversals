import Mathlib.Tactic

/-! Integer arithmetic behind the four-row bound. -/

namespace FourRows

/-- A lower bound on the number of marked edges in a link with `n` edges and link-degrees at most two. -/
def f : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 0

/-- Minus the price table, deficit over number of triangles. -/
def C : ℕ → ℕ → ℕ
  | 0, 0 => 16 | 0, 1 => 12 | 0, 2 => 12 | 0, 3 => 14 | 0, 4 => 16 | 0, 5 => 16
  | 1, 0 => 8 | 1, 1 => 7 | 1, 2 => 9 | 1, 3 => 11 | 1, 4 => 12 | 1, 5 => 13
  | 2, 0 => 4 | 2, 1 => 6 | 2, 2 => 8 | 2, 3 => 8 | 2, 4 => 10
  | _, _ => 100

theorem price_fin : ∀ (l : Fin 3) (x y : Fin 9) (r q : Fin 6),
    (r.val ≤ x.val ∧ q.val ≤ y.val ∧ x.val ≤ y.val + l.val ∧ y.val ≤ x.val + l.val ∧
      r.val + q.val < 6) →
    (6 - l.val) * (x.val + y.val)
      ≤ 2 * (x.val * y.val) + 2 * f (x.val - r.val) + 2 * f (y.val - q.val)
        + C l.val (r.val + q.val) := by
  decide +kernel

theorem price {l x y r q : ℕ} (hl : l < 3) (hx : x < 9) (hy : y < 9) (hr : r ≤ x) (hq : q ≤ y)
    (h1 : x ≤ y + l) (h2 : y ≤ x + l) (h3 : r + q < 6) :
    (6 - l) * (x + y) ≤ 2 * (x * y) + 2 * f (x - r) + 2 * f (y - q) + C l (r + q) :=
  price_fin ⟨l, hl⟩ ⟨x, hx⟩ ⟨y, hy⟩ ⟨r, by omega⟩ ⟨q, by omega⟩ ⟨hr, hq, h1, h2, h3⟩

theorem three_fin : ∀ x y : Fin 9, x.val ≤ y.val + 3 ∧ y.val ≤ x.val + 3 →
    2 * (x.val + y.val) ≤ x.val * y.val + 6 := by
  decide +kernel

theorem three {x y : ℕ} (hx : x < 9) (hy : y < 9) (h1 : x ≤ y + 3) (h2 : y ≤ x + 3) :
    2 * (x + y) ≤ x * y + 6 := three_fin ⟨x, hx⟩ ⟨y, hy⟩ ⟨h1, h2⟩

theorem saturated_fin : ∀ x y : Fin 9, x.val + y.val ≤ 8 →
    32 ≤ x.val * x.val + y.val * y.val + (8 - x.val - y.val) * (8 - x.val - y.val)
      + 2 * f x.val + 2 * f y.val + 2 * f (8 - x.val - y.val) := by
  decide +kernel

theorem saturated {x y z : ℕ} (h : x + y + z = 8) :
    32 ≤ x * x + y * y + z * z + 2 * f x + 2 * f y + 2 * f z := by
  obtain rfl : z = 8 - x - y := by omega
  exact saturated_fin ⟨x, by omega⟩ ⟨y, by omega⟩ (by dsimp only; omega)

/-- The price table suffices except at deficit zero without triangles. -/
theorem finish {l t S m F k h : ℕ} (hl : l < 3) (ht : t < 6) (hS : l + S = 16) (h3 : 3 * t ≤ S)
    (h0 : ¬ (l = 0 ∧ t = 0)) (p : (6 - l) * S ≤ 2 * m + 2 * F + 3 * C l t)
    (e2 : F + 6 * t + h + 2 * S ≤ 2 * k + 32) : 8 * S + 4 * t + h ≤ 96 + m + 2 * k := by
  obtain rfl : S = 16 - l := by omega
  interval_cases l <;> interval_cases t <;> simp only [C] at p <;> omega

/-- Opposite links differ by at most the total deficit. -/
theorem opposite {u x v y w z l : ℕ} (r0 : u + v + w ≤ 8) (r1 : u + y + z ≤ 8)
    (r2 : v + z + x ≤ 8) (r3 : w + y + x ≤ 8) (hl : l + (u + x + v + y + w + z) = 16) :
    u < 9 ∧ x < 9 ∧ u ≤ x + l ∧ x ≤ u + l :=
  ⟨by omega, by omega, by omega, by omega⟩

theorem arith0 {u v w k h : ℕ} (hS : u + u + v + v + w + w = 16)
    (e2 : f u + f u + f v + f v + f w + f w + h + 32 ≤ 2 * k + 32) :
    128 + h ≤ 96 + (u * u + v * v + w * w) + 2 * k := by
  have p := saturated (x := u) (y := v) (z := w) (by omega)
  omega

/-- `u, x`, `v, y`, `w, z` are opposite link counts; `a, b, c, d` count triangles by missing row. -/
theorem arith (u x v y w z a b c d k h : ℕ)
    (r0 : u + v + w ≤ 8) (r1 : u + y + z ≤ 8) (r2 : v + z + x ≤ 8) (r3 : w + y + x ≤ 8)
    (hu : c + d ≤ u) (hx : a + b ≤ x) (hv : b + d ≤ v) (hy : a + c ≤ y)
    (hw : b + c ≤ w) (hz : a + d ≤ z)
    (e1 : h + 3 * (a + b + c + d) ≤ k)
    (e2 : f (u - (c + d)) + f (x - (a + b)) + f (v - (b + d)) + f (y - (a + c))
      + f (w - (b + c)) + f (z - (a + d)) + 6 * (a + b + c + d) + h
      + 2 * (u + x + v + y + w + z) ≤ 2 * k + 32) :
    8 * (u + x + v + y + w + z) + 4 * (a + b + c + d) + h
      ≤ 96 + (u * x + v * y + w * z) + 2 * k := by
  -- the truncated subtractions in `e2` make `omega` split, so it stays reverted
  revert e2
  obtain ⟨S, hS⟩ : ∃ S, S = u + x + v + y + w + z := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l + S = 16 := ⟨16 - S, Nat.sub_add_cancel (by linarith)⟩
  have b1 := opposite r0 r1 r2 r3 (l := l) (by rw [← hS]; exact hl)
  have b2 := opposite (u := v) (x := y) (v := u) (y := x) (w := w) (z := z) (l := l)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have b3 := opposite (u := w) (x := z) (v := u) (y := x) (w := v) (z := y) (l := l)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have ht5 : 3 * (a + b + c + d) ≤ S := by linarith
  clear r0 r1 r2 r3
  rw [← hS]
  by_cases h4 : 4 ≤ l
  · intro _; clear * - e1 hl h4; omega
  by_cases h3 : l = 3
  · subst h3
    have p1 := three b1.1 b1.2.1 b1.2.2.1 b1.2.2.2
    have p2 := three b2.1 b2.2.1 b2.2.2.1 b2.2.2.2
    have p3 := three b3.1 b3.2.1 b3.2.2.1 b3.2.2.2
    intro _; clear * - e1 hl hS p1 p2 p3; omega
  by_cases h0 : l = 0 ∧ a + b + c + d = 0
  · obtain ⟨rfl, h0⟩ := h0
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by clear * - h0; omega
    obtain rfl : x = u := by clear * - b1; omega
    obtain rfl : y = v := by clear * - b2; omega
    obtain rfl : z = w := by clear * - b3; omega
    intro e2
    simp only [Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at e2 hl ⊢
    subst hl
    exact arith0 hS.symm e2
  have hl2 : l < 3 := by clear * - h3 h4; omega
  have ht6 : c + d + (a + b) < 6 := by clear * - ht5 hl; omega
  have p1 := price hl2 b1.1 b1.2.1 hu hx b1.2.2.1 b1.2.2.2 ht6
  have p2 := price hl2 b2.1 b2.2.1 hv hy b2.2.2.1 b2.2.2.2 (by linarith)
  have p3 := price hl2 b3.1 b3.2.1 hw hz b3.2.2.1 b3.2.2.2 (by linarith)
  rw [show b + d + (a + c) = c + d + (a + b) by ring] at p2
  rw [show b + c + (a + d) = c + d + (a + b) by ring] at p3
  have e : a + b + c + d = c + d + (a + b) := by ring
  rw [e] at ht5 h0 ⊢
  intro e2
  have q : (6 - l) * S = (6 - l) * (u + x) + (6 - l) * (v + y) + (6 - l) * (w + z) := by
    rw [hS]; ring
  exact finish hl2 ht6 hl ht5 h0 (m := u * x + v * y + w * z)
    (F := f (u - (c + d)) + f (x - (a + b)) + f (v - (b + d)) + f (y - (a + c))
      + f (w - (b + c)) + f (z - (a + d))) (by
      rw [q]; clear * - p1 p2 p3; omega) e2

end FourRows
