module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From linear inequalities to the sum of the reciprocals

Seven sorted numbers with `2 ≤ a`, `20 ≤ 4a + b`, `18 ≤ a + b + c`, `42 ≤ a + b + c + d + e + f` and
`60 ≤ 4a + b + c + d + e + f` have reciprocals with sum at most `1`. The last number only enters by
`f ≤ g`. All sums that occur are convex along segments, so it suffices to look at their ends.
-/

@[expose] public section

namespace SevenRows

/-- Convexity of the reciprocal on a segment, for a point given by its weights. -/
lemma one_div_le {x l u t : ℝ} (hl : 0 < l) (hu : 0 < u) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : x = (1 - t) * l + t * u) : 1 / x ≤ (1 - t) * (1 / l) + t * (1 / u) := by
  have hx' : 0 < x := by
    rcases h0.eq_or_lt with rfl | h
    · simpa [hx] using hl
    · rw [hx]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hl.le) (mul_pos h hu)
  rw [div_le_iff₀ hx', hx]
  have : ((1 - t) * (1 / l) + t * (1 / u)) * ((1 - t) * l + t * u) - 1 =
      t * (1 - t) * (l - u) ^ 2 / (l * u) := by
    field_simp; ring
  have : 0 ≤ t * (1 - t) * (l - u) ^ 2 / (l * u) :=
    div_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)) (mul_pos hl hu).le
  linarith

/-- A sum of four multiples of reciprocals of affine functions `p + q * s` is at most `1` on a
segment, if this holds at both ends. -/
lemma ends (w₁ p₁ q₁ w₂ p₂ q₂ w₃ p₃ q₃ w₄ p₄ q₄ : ℝ) {s l u : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (hl : l ≤ s) (hu : s ≤ u)
    (l₁ : 0 < p₁ + q₁ * l) (l₂ : 0 < p₂ + q₂ * l) (l₃ : 0 < p₃ + q₃ * l) (l₄ : 0 < p₄ + q₄ * l)
    (u₁ : 0 < p₁ + q₁ * u) (u₂ : 0 < p₂ + q₂ * u) (u₃ : 0 < p₃ + q₃ * u) (u₄ : 0 < p₄ + q₄ * u)
    (hL : w₁ * (1 / (p₁ + q₁ * l)) + w₂ * (1 / (p₂ + q₂ * l)) + w₃ * (1 / (p₃ + q₃ * l)) +
      w₄ * (1 / (p₄ + q₄ * l)) ≤ 1)
    (hU : w₁ * (1 / (p₁ + q₁ * u)) + w₂ * (1 / (p₂ + q₂ * u)) + w₃ * (1 / (p₃ + q₃ * u)) +
      w₄ * (1 / (p₄ + q₄ * u)) ≤ 1) :
    w₁ * (1 / (p₁ + q₁ * s)) + w₂ * (1 / (p₂ + q₂ * s)) + w₃ * (1 / (p₃ + q₃ * s)) +
      w₄ * (1 / (p₄ + q₄ * s)) ≤ 1 := by
  rcases (hl.trans hu).eq_or_lt with h | h
  · obtain rfl : s = l := le_antisymm (h ▸ hu) hl
    exact hL
  have hd : 0 < u - l := sub_pos.mpr h
  set t := (s - l) / (u - l) with ht
  have h0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have h1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hs : s = (1 - t) * l + t * u := by rw [ht]; field_simp; ring
  have e (p q : ℝ) : p + q * s = (1 - t) * (p + q * l) + t * (p + q * u) := by rw [hs]; ring
  have a₁ := mul_le_mul_of_nonneg_left (one_div_le l₁ u₁ h0 h1 (e _ _)) hw₁
  have a₂ := mul_le_mul_of_nonneg_left (one_div_le l₂ u₂ h0 h1 (e _ _)) hw₂
  have a₃ := mul_le_mul_of_nonneg_left (one_div_le l₃ u₃ h0 h1 (e _ _)) hw₃
  have a₄ := mul_le_mul_of_nonneg_left (one_div_le l₄ u₄ h0 h1 (e _ _)) hw₄
  have b₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 - t by linarith)
  have b₂ := mul_le_mul_of_nonneg_left hU h0
  linarith

/-- Three sorted numbers above `c` with a given sum are a convex combination of three corners. -/
lemma tail_le {c d e f S B : ℝ} (hc : 0 < c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f)
    (hS : S ≤ c + d + e + f) (h4 : 4 * c < S)
    (h₁ : 2 * (1 / c) + 2 * (1 / (S - 3 * c)) ≤ B)
    (h₂ : 1 / c + 3 * (1 / ((S - 2 * c) / 2)) ≤ B)
    (h₃ : 4 * (1 / ((S - c) / 3)) ≤ B) : 1 / d + 1 / e + 2 * (1 / f) ≤ B := by
  set r := S - 4 * c with hr
  have r0 : 0 < r := by linarith
  set q := (d - c) + (e - c) + (f - c) with hq
  have hrq : r ≤ q := by linarith
  have q0 : 0 < q := r0.trans_le hrq
  set x := 3 * (d - c) / q with hx
  set y := 2 * (e - d) / q with hy
  set z := (f - e) / q with hz
  have x0 : 0 ≤ x := div_nonneg (by linarith) q0.le
  have y0 : 0 ≤ y := div_nonneg (by linarith) q0.le
  have z0 : 0 ≤ z := div_nonneg (by linarith) q0.le
  have sum : x + y + z = 1 := by rw [hx, hy, hz]; field_simp; rw [hq]; ring
  have hd : c + x * (r / 3) ≤ d := by
    have : x * (r / 3) ≤ x * (q / 3) := mul_le_mul_of_nonneg_left (by linarith) x0
    have : x * (q / 3) = d - c := by rw [hx]; field_simp
    linarith
  have he : c + x * (r / 3) + y * (r / 2) ≤ e := by
    have h1 : x * (r / 3) ≤ x * (q / 3) := mul_le_mul_of_nonneg_left (by linarith) x0
    have h2 : y * (r / 2) ≤ y * (q / 2) := mul_le_mul_of_nonneg_left (by linarith) y0
    have h3 : x * (q / 3) = d - c := by rw [hx]; field_simp
    have h4 : y * (q / 2) = e - d := by rw [hy]; field_simp
    linarith
  have hf : c + x * (r / 3) + y * (r / 2) + z * r ≤ f := by
    have h1 : x * (r / 3) ≤ x * (q / 3) := mul_le_mul_of_nonneg_left (by linarith) x0
    have h2 : y * (r / 2) ≤ y * (q / 2) := mul_le_mul_of_nonneg_left (by linarith) y0
    have h3 : x * (q / 3) = d - c := by rw [hx]; field_simp
    have h4 : y * (q / 2) = e - d := by rw [hy]; field_simp
    have h5 : z * r ≤ z * q := mul_le_mul_of_nonneg_left hrq z0
    have h6 : z * q = f - e := by rw [hz]; field_simp
    linarith
  have three {α β γ v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
      (hv : x * α + y * β + z * γ ≤ v) :
      1 / v ≤ x * (1 / α) + y * (1 / β) + z * (1 / γ) := by
    set m := x * α + y * β + z * γ
    have m0 : 0 < m := by
      have : 0 < min α (min β γ) := lt_min hα (lt_min hβ hγ)
      have a1 := mul_le_mul_of_nonneg_left (min_le_left α (min β γ)) x0
      have a2 := mul_le_mul_of_nonneg_left ((min_le_right α (min β γ)).trans (min_le_left _ _)) y0
      have a3 := mul_le_mul_of_nonneg_left ((min_le_right α (min β γ)).trans (min_le_right _ _)) z0
      have : (x + y + z) * min α (min β γ) ≤ m := by linarith
      rw [sum, one_mul] at this
      linarith
    have line {w : ℝ} (hw : 0 < w) : 2 / m - w / m ^ 2 ≤ 1 / w := by
      rw [← sub_nonneg]
      have : 1 / w - (2 / m - w / m ^ 2) = (w - m) ^ 2 / (w * m ^ 2) := by field_simp; ring
      rw [this]; positivity
    have b1 := mul_le_mul_of_nonneg_left (line hα) x0
    have b2 := mul_le_mul_of_nonneg_left (line hβ) y0
    have b3 := mul_le_mul_of_nonneg_left (line hγ) z0
    have : x * (2 / m - α / m ^ 2) + y * (2 / m - β / m ^ 2) + z * (2 / m - γ / m ^ 2) = 1 / m := by
      have : x * (2 / m - α / m ^ 2) + y * (2 / m - β / m ^ 2) + z * (2 / m - γ / m ^ 2) =
        (x + y + z) * (2 / m) - m / m ^ 2 := by ring
      rw [this, sum]; field_simp; ring
    have := one_div_le_one_div_of_le m0 hv
    linarith
  have c₁ : (S - c) / 3 = c + r / 3 := by rw [hr]; ring
  have c₂ : (S - 2 * c) / 2 = c + r / 2 := by rw [hr]; ring
  have c₃ : S - 3 * c = c + r := by rw [hr]; ring
  rw [c₁] at h₃; rw [c₂] at h₂; rw [c₃] at h₁
  have hc' : c = (x + y + z) * c := by rw [sum, one_mul]
  have p3 : 0 < c + r / 3 := by positivity
  have p2 : 0 < c + r / 2 := by positivity
  have p1 : 0 < c + r := by positivity
  have k₁ := three (v := d) p3 hc hc (by linarith)
  have k₂ := three (v := e) p3 p2 hc (by linarith)
  have k₃ := three (v := f) p3 p2 p1 (by linarith)
  have m₁ := mul_le_mul_of_nonneg_left h₃ x0
  have m₂ := mul_le_mul_of_nonneg_left h₂ y0
  have m₃ := mul_le_mul_of_nonneg_left h₁ z0
  have : B = x * B + y * B + z * B := by rw [← add_mul, ← add_mul, sum, one_mul]
  linarith

/-- The bound when the last four numbers are at least the mean `c` that they need. -/
lemma flat {a b : ℝ} (ha : 2 ≤ a) (ab : a ≤ b) (h20 : 20 ≤ 4 * a + b) {S : ℝ}
    (hS : S = 60 - 4 * a - b ∧ a ≤ 6 ∨ S = 42 - a - b ∧ 6 ≤ a ∧ a ≤ 7) (hb : 4 * b ≤ S) :
    1 / a + 1 / b + 5 * (1 / (S / 4)) ≤ 1 := by
  rcases hS with ⟨rfl, a6⟩ | ⟨rfl, a6, a7⟩
  · -- the upper end of `b`
    have a52 : 5 / 2 ≤ a := by linarith
    have up : 1 / a + 6 * (1 / ((60 - 4 * a) / 5)) ≤ 1 := by
      have := ends 1 0 1 6 12 (-4 / 5) 0 1 0 0 1 0 (s := a) (l := 5 / 2) (u := 6) (by norm_num)
        (by norm_num) le_rfl le_rfl a52 a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1; ring_nf
    have low : 1 / a + 1 / (max a (20 - 4 * a)) +
        5 * (1 / ((60 - 4 * a - max a (20 - 4 * a)) / 4)) ≤ 1 := by
      rcases le_total a 4 with h | h
      · rw [max_eq_right (by linarith)]
        have := ends 1 0 1 1 20 (-4) 5 10 0 0 1 0 (s := a) (l := 5 / 2) (u := 4) (by norm_num)
          (by norm_num) (by norm_num) le_rfl a52 h (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        convert this using 1; ring_nf
      · rw [max_eq_left (by linarith)]
        have := ends 2 0 1 5 15 (-5 / 4) 0 1 0 0 1 0 (s := a) (l := 4) (u := 6) (by norm_num)
          (by norm_num) le_rfl le_rfl h a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        convert this using 1; ring_nf
    have m0 : a ≤ max a (20 - 4 * a) := le_max_left _ _
    have m1 : max a (20 - 4 * a) ≤ b := max_le ab (by linarith)
    have := ends 1 a 0 1 0 1 5 ((60 - 4 * a) / 4) (-1 / 4) 0 1 0 (s := b)
      (l := max a (20 - 4 * a)) (u := (60 - 4 * a) / 5) (by norm_num) (by norm_num) (by norm_num)
      le_rfl m1 (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by convert low using 1; ring_nf)
      (by convert up using 1; ring_nf)
    convert this using 1; ring_nf
  · have up : 1 / a + 6 * (1 / ((42 - a) / 5)) ≤ 1 := by
      have := ends 1 0 1 6 (42 / 5) (-1 / 5) 0 1 0 0 1 0 (s := a) (l := 6) (u := 7) (by norm_num)
        (by norm_num) le_rfl le_rfl a6 a7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1; ring_nf
    have low : 1 / a + 1 / a + 5 * (1 / ((42 - a - a) / 4)) ≤ 1 := by
      have := ends 2 0 1 5 (21 / 2) (-1 / 2) 0 1 0 0 1 0 (s := a) (l := 6) (u := 7) (by norm_num)
        (by norm_num) le_rfl le_rfl a6 a7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1; ring_nf
    have := ends 1 a 0 1 0 1 5 ((42 - a) / 4) (-1 / 4) 0 1 0 (s := b) (l := a) (u := (42 - a) / 5)
      (by norm_num) (by norm_num) (by norm_num) le_rfl ab (by linarith) (by linarith) (by linarith)
      (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
      (by convert low using 1; ring_nf) (by convert up using 1; ring_nf)
    convert this using 1; ring_nf

/-- The three corner sums at a point of a segment, from the ends of the segment. Here `c = c₀ + c₁ s`,
`b = b₀ + b₁ s`, `a = a₀ + a₁ s` and `S = S₀ + S₁ s`. -/
structure Corners (a b c S : ℝ) : Prop where
  one : 1 / a + 1 / b + 3 * (1 / c) + 2 * (1 / (S - 3 * c)) ≤ 1
  two : 1 / a + 1 / b + 2 * (1 / c) + 3 * (1 / ((S - 2 * c) / 2)) ≤ 1
  three : 1 / a + 1 / b + 1 / c + 4 * (1 / ((S - c) / 3)) ≤ 1

lemma Corners.segment {a₀ a₁ b₀ b₁ c₀ c₁ S₀ S₁ s l u : ℝ} (hl : l ≤ s) (hu : s ≤ u)
    (al : 0 < a₀ + a₁ * l) (bl : 0 < b₀ + b₁ * l) (cl : 0 < c₀ + c₁ * l)
    (Sl : 4 * (c₀ + c₁ * l) ≤ S₀ + S₁ * l)
    (au : 0 < a₀ + a₁ * u) (bu : 0 < b₀ + b₁ * u) (cu : 0 < c₀ + c₁ * u)
    (Su : 4 * (c₀ + c₁ * u) ≤ S₀ + S₁ * u)
    (L : Corners (a₀ + a₁ * l) (b₀ + b₁ * l) (c₀ + c₁ * l) (S₀ + S₁ * l))
    (U : Corners (a₀ + a₁ * u) (b₀ + b₁ * u) (c₀ + c₁ * u) (S₀ + S₁ * u)) :
    Corners (a₀ + a₁ * s) (b₀ + b₁ * s) (c₀ + c₁ * s) (S₀ + S₁ * s) := by
  constructor
  · have := ends 1 a₀ a₁ 1 b₀ b₁ 3 c₀ c₁ 2 (S₀ - 3 * c₀) (S₁ - 3 * c₁) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hl hu al bl cl (by linarith) au bu cu (by linarith)
      (by convert L.one using 1; ring_nf) (by convert U.one using 1; ring_nf)
    convert this using 1; ring_nf
  · have := ends 1 a₀ a₁ 1 b₀ b₁ 2 c₀ c₁ 3 ((S₀ - 2 * c₀) / 2) ((S₁ - 2 * c₁) / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hl hu al bl cl (by linarith) au bu cu (by linarith)
      (by convert L.two using 1; ring_nf) (by convert U.two using 1; ring_nf)
    convert this using 1; ring_nf
  · have := ends 1 a₀ a₁ 1 b₀ b₁ 1 c₀ c₁ 4 ((S₀ - c₀) / 3) ((S₁ - c₁) / 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hl hu al bl cl (by linarith) au bu cu (by linarith)
      (by convert L.three using 1; ring_nf) (by convert U.three using 1; ring_nf)
    convert this using 1; ring_nf

/-- On the face `c = S / 4` all corners are the same. -/
lemma Corners.of_flat {a b S : ℝ} (h : 1 / a + 1 / b + 5 * (1 / (S / 4)) ≤ 1) :
    Corners a b (S / 4) S := by
  constructor
  · rw [show S - 3 * (S / 4) = S / 4 by ring]; linarith
  · rw [show (S - 2 * (S / 4)) / 2 = S / 4 by ring]; linarith
  · rw [show (S - S / 4) / 3 = S / 4 by ring]; linarith

/-- A segment of the first three numbers, with `S` as in the first case. -/
lemma Corners.edge {a b c S : ℝ} (a₀ a₁ b₀ b₁ c₀ c₁ S₀ S₁ s l u : ℝ) (hl : l ≤ s) (hu : s ≤ u)
    (ha : a = a₀ + a₁ * s) (hb : b = b₀ + b₁ * s) (hc : c = c₀ + c₁ * s) (hS : S = S₀ + S₁ * s)
    (al : 0 < a₀ + a₁ * l) (bl : 0 < b₀ + b₁ * l) (cl : 0 < c₀ + c₁ * l)
    (Sl : 4 * (c₀ + c₁ * l) ≤ S₀ + S₁ * l)
    (au : 0 < a₀ + a₁ * u) (bu : 0 < b₀ + b₁ * u) (cu : 0 < c₀ + c₁ * u)
    (Su : 4 * (c₀ + c₁ * u) ≤ S₀ + S₁ * u)
    (L : Corners (a₀ + a₁ * l) (b₀ + b₁ * l) (c₀ + c₁ * l) (S₀ + S₁ * l))
    (U : Corners (a₀ + a₁ * u) (b₀ + b₁ * u) (c₀ + c₁ * u) (S₀ + S₁ * u)) : Corners a b c S := by
  subst ha hb hc hS
  exact Corners.segment hl hu al bl cl Sl au bu cu Su L U

/-- The face `c = b` for `a ≤ 6`. -/
lemma Corners.diagonal {a b : ℝ} (h1 : 5 / 2 ≤ a) (h6 : a ≤ 6) (hb : 20 - 4 * a ≤ b)
    (h18 : 18 - a ≤ 2 * b) (h5 : 5 * b ≤ 60 - 4 * a) : Corners a b b (60 - 4 * a - b) := by
  have up : Corners a ((60 - 4 * a) / 5) ((60 - 4 * a) / 5) (60 - 4 * a - (60 - 4 * a) / 5) := by
    refine .edge 0 1 12 (-4 / 5) 12 (-4 / 5) 48 (-16 / 5) a (5 / 2) 6 h1 h6 (by ring) (by ring)
      (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
  rcases le_total a (22 / 7) with h | h
  · have low : Corners a (20 - 4 * a) (20 - 4 * a) (60 - 4 * a - (20 - 4 * a)) := by
      refine .edge 0 1 20 (-4) 20 (-4) 40 0 a (5 / 2) (22 / 7) h1 h (by ring) (by ring)
        (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
    refine .edge a 0 0 1 0 1 (60 - 4 * a) (-1) b (20 - 4 * a) ((60 - 4 * a) / 5) hb (by linarith)
      (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
    · convert low using 1 <;> ring
    · convert up using 1 <;> ring
  · have low : Corners a ((18 - a) / 2) ((18 - a) / 2) (60 - 4 * a - (18 - a) / 2) := by
      refine .edge 0 1 9 (-1 / 2) 9 (-1 / 2) 51 (-7 / 2) a (22 / 7) 6 h h6 (by ring) (by ring)
        (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
    refine .edge a 0 0 1 0 1 (60 - 4 * a) (-1) b ((18 - a) / 2) ((60 - 4 * a) / 5) (by linarith)
      (by linarith) (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
    · convert low using 1 <;> ring
    · convert up using 1 <;> ring

/-- The face `a + b + c = 18` for `a ≤ 6`. -/
lemma Corners.eighteen {a b : ℝ} (h6 : a ≤ 6) (ab : a ≤ b) (hb : 20 - 4 * a ≤ b)
    (h18 : 2 * b ≤ 18 - a) : Corners a b (18 - a - b) (60 - 4 * a - b) := by
  have h1 : 22 / 7 ≤ a := by linarith
  have up : Corners a ((18 - a) / 2) (18 - a - (18 - a) / 2) (60 - 4 * a - (18 - a) / 2) := by
    have := Corners.diagonal (a := a) (b := (18 - a) / 2) (by linarith) h6 (by linarith)
      (by linarith) (by linarith)
    convert this using 1; ring
  rcases le_total a 4 with h | h
  · have low : Corners a (20 - 4 * a) (18 - a - (20 - 4 * a)) (60 - 4 * a - (20 - 4 * a)) := by
      refine .edge 0 1 20 (-4) (-2) 3 40 0 a (22 / 7) 4 h1 h (by ring) (by ring)
        (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
    refine .edge a 0 0 1 (18 - a) (-1) (60 - 4 * a) (-1) b (20 - 4 * a) ((18 - a) / 2) hb
      (by linarith) (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
    · convert low using 1 <;> ring
    · convert up using 1 <;> ring
  · have low : Corners a a (18 - a - a) (60 - 4 * a - a) := by
      refine .edge 0 1 0 1 18 (-2) 60 (-5) a 4 6 h h6 (by ring) (by ring)
        (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
    refine .edge a 0 0 1 (18 - a) (-1) (60 - 4 * a) (-1) b a ((18 - a) / 2) ab
      (by linarith) (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
    · convert low using 1 <;> ring
    · convert up using 1 <;> ring

/-- The face `c = b` for `6 ≤ a`. -/
lemma Corners.diagonal' {a b : ℝ} (h6 : 6 ≤ a) (h7 : a ≤ 7) (ab : a ≤ b)
    (h5 : 5 * b ≤ 42 - a) : Corners a b b (42 - a - b) := by
  have up : Corners a ((42 - a) / 5) ((42 - a) / 5) (42 - a - (42 - a) / 5) := by
    refine .edge 0 1 (42 / 5) (-1 / 5) (42 / 5) (-1 / 5) (168 / 5) (-4 / 5) a 6 7 h6 h7 (by ring)
      (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
  have low : Corners a a a (42 - a - a) := by
    refine .edge 0 1 0 1 0 1 42 (-2) a 6 7 h6 h7 (by ring) (by ring)
      (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;> norm_num
  refine .edge a 0 0 1 0 1 (42 - a) (-1) b a ((42 - a) / 5) ab (by linarith)
    (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · convert low using 1 <;> ring
  · convert up using 1 <;> ring

/-- **Five linear inequalities imply the reciprocal inequality**, for seven sorted numbers. -/
theorem reciprocal_le {a b c d e f g : ℝ} (h2 : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (de : d ≤ e) (ef : e ≤ f) (fg : f ≤ g) (h20 : 20 ≤ 4 * a + b) (h18 : 18 ≤ a + b + c)
    (h42 : 42 ≤ a + b + c + d + e + f) (h60 : 60 ≤ 4 * a + b + c + d + e + f) :
    1 / a + 1 / b + 1 / c + 1 / d + 1 / e + 1 / f + 1 / g ≤ 1 := by
  have mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx h
  have gf := mono (by linarith) fg
  rcases le_total 7 a with h7 | h7
  · have := mono (y := a) (by norm_num) h7
    have := mono (y := b) (by norm_num : (0 : ℝ) < 7) (by linarith)
    have := mono (y := c) (by norm_num : (0 : ℝ) < 7) (by linarith)
    have := mono (y := d) (by norm_num : (0 : ℝ) < 7) (by linarith)
    have := mono (y := e) (by norm_num : (0 : ℝ) < 7) (by linarith)
    have := mono (y := f) (by norm_num : (0 : ℝ) < 7) (by linarith)
    linarith
  obtain ⟨S, hS, hle⟩ : ∃ S, (S = 60 - 4 * a - b ∧ a ≤ 6 ∨ S = 42 - a - b ∧ 6 ≤ a ∧ a ≤ 7) ∧
      S ≤ c + d + e + f := by
    rcases le_total a 6 with h | h
    · exact ⟨_, Or.inl ⟨rfl, h⟩, by linarith⟩
    · exact ⟨_, Or.inr ⟨rfl, h, h7⟩, by linarith⟩
  -- all numbers from `c` on are at least `x`
  have large {x : ℝ} (hx : 0 < x) (h : x ≤ c) (hB : 1 / a + 1 / b + 5 * (1 / x) ≤ 1) :
      1 / a + 1 / b + 1 / c + 1 / d + 1 / e + 1 / f + 1 / g ≤ 1 := by
    have := mono hx h
    have := mono (y := d) hx (by linarith)
    have := mono (y := e) hx (by linarith)
    have := mono (y := f) hx (by linarith)
    linarith
  rcases lt_or_ge (4 * c) S with h4 | h4
  · -- the three corners
    have corners : Corners a b c S := by
      have flat := Corners.of_flat (flat h2 ab h20 hS (by linarith))
      rcases hS with ⟨rfl, a6⟩ | ⟨rfl, a6, a7⟩
      · have a52 : 5 / 2 ≤ a := by linarith
        rcases le_total (18 - a) (2 * b) with h | h
        · have low := Corners.diagonal a52 a6 (by linarith) h (by linarith)
          refine .edge a 0 b 0 0 1 (60 - 4 * a - b) 0 c b ((60 - 4 * a - b) / 4) bc (by linarith)
            (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
          · convert low using 1 <;> ring
          · convert flat using 1 <;> ring
        · have low := Corners.eighteen a6 ab (by linarith) h
          refine .edge a 0 b 0 0 1 (60 - 4 * a - b) 0 c (18 - a - b) ((60 - 4 * a - b) / 4)
            (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) ?_ ?_
          · convert low using 1 <;> ring
          · convert flat using 1 <;> ring
      · have low := Corners.diagonal' a6 a7 ab (by linarith)
        refine .edge a 0 b 0 0 1 (42 - a - b) 0 c b ((42 - a - b) / 4) bc (by linarith)
          (by ring) (by ring) (by ring) (by ring) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
        · convert low using 1 <;> ring
        · convert flat using 1 <;> ring
    have := tail_le (B := 1 - 1 / a - 1 / b - 1 / c) (by linarith) cd de ef hle h4
      (by linarith [corners.one]) (by linarith [corners.two]) (by linarith [corners.three])
    linarith
  · rcases le_total (4 * b) S with hb | hb
    · exact large (by linarith) (by linarith) (flat h2 ab h20 hS hb)
    · -- all numbers from `b` on are at least `x`
      have all {x : ℝ} (hx : 0 < x) (h : x ≤ b) (hB : 1 / a + 6 * (1 / x) ≤ 1) :
          1 / a + 1 / b + 1 / c + 1 / d + 1 / e + 1 / f + 1 / g ≤ 1 := by
        have := mono hx h
        exact large hx (h.trans bc) (by linarith)
      rcases hS with ⟨rfl, a6⟩ | ⟨rfl, a6, a7⟩
      · rcases le_total a (5 / 2) with h | h
        · refine all (x := 20 - 4 * a) (by linarith) (by linarith) ?_
          have := ends 1 0 1 6 20 (-4) 0 1 0 0 1 0 (s := a) (l := 2) (u := 5 / 2) (by norm_num)
            (by norm_num) le_rfl le_rfl h2 h (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          convert this using 1; ring_nf
        · refine all (x := (60 - 4 * a) / 5) (by linarith) (by linarith) ?_
          have := ends 1 0 1 6 12 (-4 / 5) 0 1 0 0 1 0 (s := a) (l := 5 / 2) (u := 6)
            (by norm_num) (by norm_num) le_rfl le_rfl h a6 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
          convert this using 1; ring_nf
      · refine all (x := (42 - a) / 5) (by linarith) (by linarith) ?_
        have := ends 1 0 1 6 (42 / 5) (-1 / 5) 0 1 0 0 1 0 (s := a) (l := 6) (u := 7)
          (by norm_num) (by norm_num) le_rfl le_rfl a6 a7 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        convert this using 1; ring_nf

end SevenRows
