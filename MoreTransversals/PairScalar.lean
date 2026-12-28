module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The inequality behind the case of two blockers

`x` and `y` are the masses of the free labels in the two rows, and `m` is the mass of the pairs of
such labels without a conflict. A single is a label with exactly one blocker. It has the weight
`w`, the mass `t` of its neighbours among the free labels of the other row, a cost `S`, and the
mass `P` of its completions.
-/

namespace MoreTransversals

open Finset

/-- The conditions on the singles of one row; `x` belongs to this row and `y` to the other. -/
structure Singles {α : Type*} (I : Finset α) (w t S P : α → ℝ) (x y m : ℝ) : Prop where
  w0 : ∀ v ∈ I, 0 ≤ w v
  t0 : ∀ v ∈ I, 0 ≤ t v
  t1 : ∀ v ∈ I, t v ≤ 1
  ty : ∀ v ∈ I, t v ≤ y
  S0 : ∀ v ∈ I, 0 ≤ S v
  P0 : ∀ v ∈ I, 0 ≤ P v
  far : ∀ v ∈ I, (y - t v) * (x + t v - S v) ≤ P v + m
  near : ∀ v ∈ I, ∃ b, 0 ≤ b ∧ 1 + t v - S v ≤ b ∧ b * (y - t v - 1) ≤ P v
  deg : ∑ v ∈ I, w v * t v ≤ y * (1 - x) + m

/-- A concave function on an interval. -/
theorem concave_ge' {a l r c0 c1 k : ℝ} (hl : l ≤ a) (hr : a ≤ r)
    (h1 : k ≤ c0 + c1 * l - l ^ 2) (h2 : k ≤ c0 + c1 * r - r ^ 2) : k ≤ c0 + c1 * a - a ^ 2 := by
  rcases hl.eq_or_lt with rfl | hl
  · exact h1
  have : 0 < r - l := by linarith
  refine le_of_mul_le_mul_right ?_ this
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ r - a),
    mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a - l),
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ r - a) (by linarith : 0 ≤ a - l)) this.le]

/-- One single, if the other row has much more free mass. -/
theorem single_far {x z t S b P m s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxz : x < z) (hz : z ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hS : 0 ≤ S) (hP : 0 ≤ P) (hm : x * z ≤ m) (hb : 1 + t - S ≤ b)
    (h1 : (1 + z - t) * (x + t - S) ≤ P + m) (h2 : b * (z - t) ≤ P) :
    (1 + s) * (x + z - S) - s ^ 2 / 2 ≤ 2 * (P + m) := by
  have hm0 : 0 ≤ m := (mul_nonneg hx (by linarith)).trans hm
  rcases le_or_gt (x + z - S) 0 with hE | hE
  · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + s) hE
    linarith [sq_nonneg s]
  -- the main bound
  have key : (x + z - S) / 2 + ((x + z - S) / 2) ^ 2 ≤ P + m := by
    obtain ⟨e, he⟩ : ∃ e, e = (x + z - S) / 2 := ⟨_, rfl⟩
    rw [← he]
    have hez : e < z := by linarith
    have he0 : 0 < e := by linarith
    have hS' : S = x + z - 2 * e := by linarith
    subst hS'
    rcases le_total (1 + z - t) (1 + e) with ha | ha
    · refine le_trans ?_ h1
      have := concave_ge' (a := 1 + z - t) (l := z) (r := 1 + e) (c0 := 0) (c1 := 1 + 2 * e)
        (k := e + e ^ 2) (by linarith) ha (by nlinarith) (by nlinarith)
      nlinarith
    · have h3 : (1 + t - (x + z - 2 * e)) * (z - t) + x * z ≤ P + m := by
        have := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ z - t)
        linarith
      refine le_trans ?_ h3
      have := concave_ge' (a := 1 + z - t) (l := 1 + e) (r := 1 + z)
        (c0 := -(2 - x + 2 * e) + x * z) (c1 := 3 - x + 2 * e)
        (k := e + e ^ 2) ha (by linarith) (by nlinarith [mul_nonneg hx (by linarith : 0 ≤ z - e)])
        (by nlinarith)
      nlinarith
  nlinarith [sq_nonneg (x + z - S - s)]

/-- The end of the second case. -/
theorem far_end {x z s α B M : ℝ} (hx : 0 ≤ x) (hxz : x < z) (hz : z ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hB : 0 ≤ B) (hα : 1 + s - x - B ≤ α) (hα2 : α ≤ 2) (hM : x * z ≤ M)
    (hQ : s < x + z) :
    0 ≤ (4 - 2 * α) * M + (1 + s) * ((α - 1) * (x + z) + B) - α * s ^ 2 / 2 := by
  have h1 : (4 - 2 * α) * (x * z) ≤ (4 - 2 * α) * M :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have hxz0 : 0 ≤ x * z := mul_nonneg hx (by linarith)
  have q1 : 2 * (x * z) ≤ x + z := by nlinarith
  have slope : 0 ≤ (1 + s) * (x + z) - 2 * (x * z) - s ^ 2 / 2 := by nlinarith
  have h2 := mul_nonneg (by linarith : 0 ≤ α - (1 + s - x - B)) slope
  have h3 : 0 ≤ B * (2 * (x * z) + (1 + s) * (1 - (x + z)) + s ^ 2 / 2) := by
    refine mul_nonneg hB ?_
    have : x + z - 1 ≤ x * z := by nlinarith
    nlinarith
  have h4 : 0 ≤ 2 * (1 - (s - x)) * (x * z) + (1 + s) * (s - x) * (x + z) -
      (1 + (s - x)) * s ^ 2 / 2 := by
    rcases le_total (s - x) 0 with hr | hr
    · have a1 : (1 + s) * (s - x) * (2 * z) ≤ (1 + s) * (s - x) * (x + z) :=
        mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) hr)
      have a2 : 0 ≤ 2 * z * (s + (s - x) ^ 2) - (1 + (s - x)) * s ^ 2 / 2 := by
        have : s ^ 2 ≤ 2 * z * s := by nlinarith
        have : (1 + (s - x)) * s ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
        nlinarith [mul_nonneg (by linarith : 0 ≤ z) (sq_nonneg (s - x)), sq_nonneg s]
      nlinarith
    · have hr1 : s - x ≤ 1 := by linarith
      have a1 : 2 * (1 - (s - x)) * (x * x) ≤ 2 * (1 - (s - x)) * (x * z) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have a2 : (1 + s) * (s - x) * s ≤ (1 + s) * (s - x) * (x + z) :=
        mul_le_mul_of_nonneg_left hQ.le (mul_nonneg (by linarith) hr)
      have a3 : 0 ≤ 2 * (1 - (s - x)) * (x * x) + (1 + s) * (s - x) * s -
          (1 + (s - x)) * s ^ 2 / 2 := by
        have e : 2 * (1 - (s - x)) * (x * x) + (1 + s) * (s - x) * s -
            (1 + (s - x)) * s ^ 2 / 2 = 3 / 2 * (1 - (s - x)) * x ^ 2 + (s - x) ^ 2 / 2 +
              ((s - x) * (s ^ 2 - x ^ 2) / 2) := by ring
        have : 0 ≤ (s - x) * (s ^ 2 - x ^ 2) / 2 := by
          have : 0 ≤ s ^ 2 - x ^ 2 := by nlinarith
          positivity
        have : 0 ≤ 1 - (s - x) := by linarith
        rw [e]
        positivity
      linarith
  nlinarith

theorem pair_sorted {α β : Type*} {I : Finset α} {J : Finset β} {w t S P : α → ℝ}
    {w' t' S' P' : β → ℝ} {x y m s B Λ : ℝ} (hI : Singles I w t S P x y m)
    (hJ : Singles J w' t' S' P' y x m) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hm : 0 ≤ m) (hm1 : x * (y - 1) ≤ m)
    (hI2 : x + ∑ v ∈ I, w v ≤ 2) (hJ2 : y + ∑ v ∈ J, w' v ≤ 2)
    (hsum : x + y + ∑ v ∈ I, w v + ∑ v ∈ J, w' v + B = 3 + s)
    (hS : ∑ v ∈ I, w v * S v + ∑ v ∈ J, w' v * S' v ≤ Λ + s) :
    (1 + s) * (x + y - 1 - s - B - Λ) ≤
      4 * m + 2 * (∑ v ∈ I, w v * P v + ∑ v ∈ J, w' v * P' v) := by
  have hP : 0 ≤ ∑ v ∈ I, w v * P v := sum_nonneg fun v hv ↦ mul_nonneg (hI.w0 v hv) (hI.P0 v hv)
  have hP' : 0 ≤ ∑ v ∈ J, w' v * P' v :=
    sum_nonneg fun v hv ↦ mul_nonneg (hJ.w0 v hv) (hJ.P0 v hv)
  have hS1 : 0 ≤ ∑ v ∈ I, w v * S v := sum_nonneg fun v hv ↦ mul_nonneg (hI.w0 v hv) (hI.S0 v hv)
  have hS2 : 0 ≤ ∑ v ∈ J, w' v * S' v :=
    sum_nonneg fun v hv ↦ mul_nonneg (hJ.w0 v hv) (hJ.S0 v hv)
  have hα' : 0 ≤ ∑ v ∈ J, w' v := sum_nonneg fun v hv ↦ hJ.w0 v hv
  rcases le_or_gt (x + y - 1 - s - B - Λ) 0 with hT | hT
  · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + s) hT
    linarith
  rcases le_or_gt y (1 + x) with hyx | hyx
  · -- the masses do not differ much
    obtain ⟨W, hW⟩ : ∃ W, W = max (y - 1) 0 := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := hW ▸ le_max_right _ _
    have hWy : y - 1 ≤ W := hW ▸ le_max_left _ _
    have hWx : W ≤ x := hW ▸ max_le (by linarith) hx
    have hy0 : 0 ≤ y := hx.trans hxy
    have a1 : x * y * ∑ v ∈ I, w v - (x - W) * ∑ v ∈ I, w v * t v - y * ∑ v ∈ I, w v * S v ≤
        ∑ v ∈ I, w v * P v + m * ∑ v ∈ I, w v := by
      simp only [mul_sum]
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun v hv ↦ ?_
      have h1 : x * y - (x - W) * t v - y * S v ≤ P v + m := by
        refine le_trans ?_ (hI.far v hv)
        have h2 : W * t v ≤ (y - t v) * t v := by
          refine mul_le_mul_of_nonneg_right ?_ (hI.t0 v hv)
          rw [hW]
          exact max_le (by linarith [hI.t1 v hv]) (by linarith [hI.ty v hv])
        nlinarith [mul_nonneg (hI.t0 v hv) (hI.S0 v hv)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (hI.w0 v hv)]
    have a2 : x * y * ∑ v ∈ J, w' v - y * ∑ v ∈ J, w' v * t' v - y * ∑ v ∈ J, w' v * S' v ≤
        ∑ v ∈ J, w' v * P' v + m * ∑ v ∈ J, w' v := by
      simp only [mul_sum]
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun v hv ↦ ?_
      have h1 : x * y - y * t' v - y * S' v ≤ P' v + m := by
        refine le_trans ?_ (hJ.far v hv)
        have h2 : 0 ≤ (x - t' v) * t' v :=
          mul_nonneg (by linarith [hJ.ty v hv]) (hJ.t0 v hv)
        nlinarith [mul_nonneg (hJ.t0 v hv) (hJ.S0 v hv),
          mul_nonneg (by linarith : 0 ≤ y - x) (hJ.S0 v hv)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (hJ.w0 v hv)]
    have b1 := mul_le_mul_of_nonneg_left hI.deg (by linarith : 0 ≤ x - W)
    have b2 := mul_le_mul_of_nonneg_left hJ.deg hy0
    have b3 := mul_le_mul_of_nonneg_left hS hy0
    generalize ∑ v ∈ I, w v * P v = p at *
    generalize ∑ v ∈ J, w' v * P' v = p' at *
    generalize ∑ v ∈ I, w v * S v = c at *
    generalize ∑ v ∈ J, w' v * S' v = c' at *
    generalize ∑ v ∈ I, w v * t v = r at *
    generalize ∑ v ∈ J, w' v * t' v = r' at *
    generalize ∑ v ∈ I, w v = α at *
    generalize ∑ v ∈ J, w' v = α' at *
    have hα : α = 3 + s - x - y - B - α' := by linarith
    subst hα
    have main : y * (x + y - 1 - s - B - Λ) + x * y * (s - W) + y * (W - (y - 1)) +
        B * (m + y * (1 - x)) ≤ p + p' + (3 + s - W) * m := by nlinarith
    have hx1 : 0 ≤ B * (m + y * (1 - x)) := mul_nonneg hB (by nlinarith)
    rcases le_total y 1 with hy1 | hy1
    · have hW' : W = 0 := by rw [hW]; exact max_eq_right (by linarith)
      subst hW'
      have t1 : x + y - 1 - s - B - Λ ≤ x * y := by nlinarith
      have t2 : x + y - 1 - s - B - Λ ≤ y := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left t1 hs,
        mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ 1 - y)]
    · have hW' : W = y - 1 := by rw [hW]; exact max_eq_left (by linarith)
      subst hW'
      rcases le_total (y - 1) s with hws | hws
      · have t1 : x + y - 1 - s - B - Λ ≤ x * y := by
          have : x * 1 ≤ x * y := mul_le_mul_of_nonneg_left hy1 hx
          linarith
        nlinarith [mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ s - (y - 1))]
      · have t1 : x * y * (y - 1 - s) ≤ (y - s) * m := by
          have : x * y * (y - 1 - s) ≤ (y - s) * (x * (y - 1)) := by nlinarith
          exact this.trans (mul_le_mul_of_nonneg_left hm1 (by linarith))
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 + s ≤ y) hT.le]
  · -- the second row has much more free mass
    obtain ⟨z, hz⟩ : ∃ z, y = 1 + z := ⟨y - 1, by ring⟩
    subst hz
    have hm1' : x * z ≤ m := by linarith [show x * (1 + z - 1) = x * z by ring]
    have a1 : (1 + s) * ((x + z) * ∑ v ∈ I, w v - ∑ v ∈ I, w v * S v) -
        s ^ 2 / 2 * ∑ v ∈ I, w v ≤ 2 * (∑ v ∈ I, w v * P v + m * ∑ v ∈ I, w v) := by
      simp only [mul_sum]
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨b, -, hb1, hb2⟩ := hI.near v hv
      have h1 := single_far (s := s) hs hx (by linarith) (by linarith) (hI.t0 v hv) (hI.t1 v hv)
        (hI.S0 v hv) (hI.P0 v hv) hm1' hb1 (hI.far v hv) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 (hI.w0 v hv)]
    generalize ∑ v ∈ I, w v * P v = p at *
    generalize ∑ v ∈ J, w' v * P' v = p' at *
    generalize ∑ v ∈ I, w v * S v = c at *
    generalize ∑ v ∈ J, w' v * S' v = c' at *
    generalize ∑ v ∈ I, w v = α at *
    generalize ∑ v ∈ J, w' v = α' at *
    have := far_end (x := x) (z := z) (s := s) (α := α) (B := B) (M := m) hx (by linarith)
      (by linarith) hs hs1 hB (by linarith) (by linarith) hm1' (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (by linarith : c ≤ Λ + s) (by linarith : 0 ≤ 1 + s)
    linarith

/-- **Two blockers.** -/
theorem pair_scalar {α β : Type*} {I : Finset α} {J : Finset β} {w t S P : α → ℝ}
    {w' t' S' P' : β → ℝ} {x y m s B Λ : ℝ} (hI : Singles I w t S P x y m)
    (hJ : Singles J w' t' S' P' y x m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hm : 0 ≤ m) (hm1 : x * (y - 1) ≤ m) (hm2 : y * (x - 1) ≤ m)
    (hI2 : x + ∑ v ∈ I, w v ≤ 2) (hJ2 : y + ∑ v ∈ J, w' v ≤ 2)
    (hsum : x + y + ∑ v ∈ I, w v + ∑ v ∈ J, w' v + B = 3 + s)
    (hS : ∑ v ∈ I, w v * S v + ∑ v ∈ J, w' v * S' v ≤ Λ + s) :
    (1 + s) * (x + y - 1 - s - B - Λ) ≤
      4 * m + 2 * (∑ v ∈ I, w v * P v + ∑ v ∈ J, w' v * P' v) := by
  have h1 : 0 ≤ ∑ v ∈ I, w v := sum_nonneg fun v hv ↦ hI.w0 v hv
  have h2 : 0 ≤ ∑ v ∈ J, w' v := sum_nonneg fun v hv ↦ hJ.w0 v hv
  rcases le_total x y with h | h
  · exact pair_sorted hI hJ hx h (by linarith) hs hs1 hB hΛ hm hm1 hI2 hJ2 hsum hS
  · have := pair_sorted hJ hI hy h (by linarith) hs hs1 hB hΛ hm hm2 hJ2 hI2 (by linarith)
      (by linarith : _ ≤ Λ + s)
    linarith

end MoreTransversals
