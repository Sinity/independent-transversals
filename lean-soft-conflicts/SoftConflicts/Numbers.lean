module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

/-!
# The numbers for one row, a path and a ring

For `0 ≤ u ≤ 1 / 100` let `s = √(1 - u)`, `a = (1 + s) / 2` and `b = (1 - s) / 2`, the two roots of
`z ^ 2 = z - u / 4`. The logarithms of `1 / a` and `a / s` are compared with their expansions to
the third order.
-/

namespace SoftConflicts

open Real

/-- The larger root of `z ^ 2 = z - u / 4`. -/
noncomputable def big (u : ℝ) : ℝ := (1 + √(1 - u)) / 2

/-- The smaller root of `z ^ 2 = z - u / 4`. -/
noncomputable def small (u : ℝ) : ℝ := (1 - √(1 - u)) / 2

/-- The difference between `log (big u)` and its second-order expansion. -/
noncomputable def third (u : ℝ) : ℝ := log (big u) + u / 4 + 3 * u ^ 2 / 32

theorem big_add_small (u : ℝ) : big u + small u = 1 := by unfold big small; ring

theorem big_sub_small (u : ℝ) : big u - small u = √(1 - u) := by unfold big small; ring

variable {u : ℝ}

theorem big_mul_small (hu : u ≤ 1) : big u * small u = u / 4 := by
  have := sq_sqrt (sub_nonneg.mpr hu)
  unfold big small
  nlinarith

theorem big_pos (u : ℝ) : 0 < big u := by
  unfold big
  positivity

theorem small_nonneg (h0 : 0 ≤ u) : 0 ≤ small u := by
  have : √(1 - u) ≤ 1 := sqrt_le_one.mpr (by linarith)
  unfold small
  linarith

theorem small_pos (h0 : 0 < u) : 0 < small u := by
  have : √(1 - u) < 1 := by
    rw [sqrt_lt' one_pos]
    linarith
  unfold small
  linarith

theorem le_sqrt_one_sub (h : u ≤ 1 / 100) : 99 / 100 ≤ √(1 - u) :=
  le_sqrt_of_sq_le (by linarith)

/-- Bounds for `1 / √(1 - u)` to the third order. -/
theorem inv_sqrt_bounds (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    1 + u / 2 + 3 * u ^ 2 / 8 + 5 * u ^ 3 / 16 ≤ 1 / √(1 - u) ∧
      1 / √(1 - u) ≤ 1 + u / 2 + 3 * u ^ 2 / 8 + u ^ 3 / 3 := by
  have hs := le_sqrt_one_sub h1
  have hq := sq_sqrt (show 0 ≤ 1 - u by linarith)
  set s := √(1 - u)
  have hs0 : 0 < s := by linarith
  have h3 : 0 ≤ u ^ 3 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, hq]
    have : 0 ≤ u ^ 4 * (35 / 64 + 7 * u / 32 + 35 * u ^ 2 / 256 + 25 * u ^ 3 / 256) := by positivity
    nlinarith
  · rw [div_le_iff₀ hs0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hq]
    have : 0 ≤ u ^ 3 *
        (1 / 24 - 109 * u / 192 - 43 * u ^ 2 / 192 - 5 * u ^ 3 / 36 - u ^ 4 / 9) := by
      refine mul_nonneg h3 ?_
      have h2 : u ^ 2 ≤ u := by nlinarith
      have h3' : u ^ 3 ≤ u := by nlinarith
      have h4 : u ^ 4 ≤ u := by nlinarith [sq_nonneg (u ^ 2)]
      linarith
    nlinarith

/-- A function on `[0, 1 / 100]` with value `0` at `0` and nonnegative derivative is nonnegative. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → x ≤ 1 / 100 → HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 < x → x ≤ 1 / 100 → 0 ≤ f' x) (hu : 0 ≤ u) (h1 : u ≤ 1 / 100) : 0 ≤ f u := by
  have mono : MonotoneOn f (Set.Icc 0 (1 / 100)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    all_goals rw [interior_Icc] at hx
    · exact (hd x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
    · rw [(hd x hx.1.le hx.2.le).deriv]
      exact hf x hx.1 hx.2.le
  rw [← h0]
  exact mono ⟨le_rfl, by norm_num⟩ ⟨hu, h1⟩ hu

theorem hasDerivAt_sqrt_one_sub {x : ℝ} (h : x ≤ 1 / 100) :
    HasDerivAt (fun x => √(1 - x)) (-1 / (2 * √(1 - x))) x :=
  ((hasDerivAt_id x).const_sub 1).sqrt (by simp only [id]; linarith)

/-- `third u` is negative of third order. -/
theorem third_le (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) : third u ≤ -(5 * u ^ 3 / 96) := by
  have key := nonneg_of_deriv (u := u) (f := fun x => -(5 * x ^ 3 / 96) - third x)
    (f' := fun x => -(5 * (3 * x ^ 2) / 96) -
      ((-1 / (2 * √(1 - x))) / 2 / big x + 1 / 4 + 3 * (2 * x) / 32)) ?_ ?_ ?_ h0 h1
  · linarith
  · norm_num [third, big]
  · intro x _ hx
    have hb : HasDerivAt big ((-1 / (2 * √(1 - x))) / 2) x :=
      ((hasDerivAt_sqrt_one_sub hx).const_add 1).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    exact (((h3.const_mul 5).div_const 96).neg).sub
      (((hb.log (big_pos x).ne').add ((hasDerivAt_id x).div_const 4)).add
        ((h2.const_mul 3).div_const 32))
  · intro x hx hx1
    have hq := sq_sqrt (show 0 ≤ 1 - x by linarith)
    have hs := le_sqrt_one_sub hx1
    have hl := (inv_sqrt_bounds hx.le hx1).1
    have e : (-1 / (2 * √(1 - x))) / 2 / big x = -(1 / √(1 - x) - 1) / (2 * x) := by
      have hx' : x = (1 - √(1 - x)) * (1 + √(1 - x)) := by nlinarith
      have hs1 : √(1 - x) ≠ 1 := fun h => by rw [h] at hx'; linarith
      have hs1' : 1 - √(1 - x) ≠ 0 := sub_ne_zero.mpr hs1.symm
      unfold big
      generalize √(1 - x) = s at *
      subst hx'
      have : s ≠ 0 := by linarith
      have : 1 + s ≠ 0 := by linarith
      field_simp
    rw [e]
    have : 1 / 4 + 3 * x / 16 + 5 * x ^ 2 / 32 ≤ (1 / √(1 - x) - 1) / (2 * x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [neg_div]
    linarith

/-- The factor of the two ends of a path. -/
theorem le_log_ends (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    u / 4 + 5 * u ^ 2 / 32 + u ^ 3 / 9 ≤ log (big u / √(1 - u)) := by
  have key := nonneg_of_deriv (u := u)
    (f := fun x => third x - x / 4 - 3 * x ^ 2 / 32 - log (1 - x) / 2 -
      (x / 4 + 5 * x ^ 2 / 32 + x ^ 3 / 9))
    (f' := fun x => ((-1 / (2 * √(1 - x))) / 2 / big x + 1 / 4 + 3 * (2 * x) / 32) - 1 / 4 -
      3 * (2 * x) / 32 - -1 / (1 - x) / 2 - (1 / 4 + 5 * (2 * x) / 32 + 3 * x ^ 2 / 9))
    ?_ ?_ ?_ h0 h1
  · have hs : 0 < √(1 - u) := by linarith [le_sqrt_one_sub h1]
    rw [log_div (big_pos u).ne' hs.ne', log_sqrt (by linarith)]
    unfold third at key
    linarith
  · norm_num [third, big]
  · intro x _ hx
    have hb : HasDerivAt big ((-1 / (2 * √(1 - x))) / 2) x :=
      ((hasDerivAt_sqrt_one_sub hx).const_add 1).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h4 := (hasDerivAt_id x).div_const 4
    exact (((((hb.log (big_pos x).ne').add h4).add ((h2.const_mul 3).div_const 32)).sub h4).sub
      ((h2.const_mul 3).div_const 32)).sub
        ((((hasDerivAt_id x).const_sub 1).log (by simp only [id]; linarith)).div_const 2) |>.sub
      ((h4.add ((h2.const_mul 5).div_const 32)).add (h3.div_const 9))
  · intro x hx hx1
    have hq := sq_sqrt (show 0 ≤ 1 - x by linarith)
    have hs := le_sqrt_one_sub hx1
    have hl := (inv_sqrt_bounds hx.le hx1).2
    have e : (-1 / (2 * √(1 - x))) / 2 / big x = -(1 / √(1 - x) - 1) / (2 * x) := by
      have hx' : x = (1 - √(1 - x)) * (1 + √(1 - x)) := by nlinarith
      have hs1 : √(1 - x) ≠ 1 := fun h => by rw [h] at hx'; linarith
      have hs1' : 1 - √(1 - x) ≠ 0 := sub_ne_zero.mpr hs1.symm
      unfold big
      generalize √(1 - x) = s at *
      subst hx'
      have : s ≠ 0 := by linarith
      have : 1 + s ≠ 0 := by linarith
      field_simp
    rw [e]
    have h5 : (1 / √(1 - x) - 1) / (2 * x) ≤ 1 / 4 + 3 * x / 16 + x ^ 2 / 6 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h6 : 1 + x + x ^ 2 ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos hx 3]
    rw [neg_div, neg_div]
    linarith

/-- The quotient of the two roots. -/
noncomputable def ratio (u : ℝ) : ℝ := small u / big u

theorem ratio_nonneg (h0 : 0 ≤ u) : 0 ≤ ratio u := div_nonneg (small_nonneg h0) (big_pos u).le

theorem ratio_pos (h0 : 0 < u) : 0 < ratio u := div_pos (small_pos h0) (big_pos u)

theorem ratio_le (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) : ratio u ≤ u * (100 / 396) := by
  have hs := le_sqrt_one_sub h1
  have hb : 199 / 200 ≤ big u := by unfold big; linarith
  have hm := big_mul_small (show u ≤ 1 by linarith)
  have hn := small_nonneg h0
  unfold ratio
  rw [div_le_iff₀ (big_pos u)]
  have : small u * (199 / 200) ≤ u / 4 := by nlinarith
  nlinarith

theorem ratio_le_one (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) : ratio u ≤ 1 := by
  linarith [ratio_le h0 h1]

theorem ratio_cube_le (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) : ratio u ^ 3 ≤ u ^ 3 / 60 := by
  refine (pow_le_pow_left₀ (ratio_nonneg h0) (ratio_le h0 h1) 3).trans ?_
  have : 0 ≤ u ^ 3 := by positivity
  rw [mul_pow]
  linarith

/-- One row alone. -/
theorem one_row_bound (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    exp (third u) * (1 + ratio u ^ 3) ≤ 1 := by
  have h3 := ratio_cube_le h0 h1
  have h4 := third_le h0 h1
  have h5 : 0 ≤ u ^ 3 := by positivity
  calc exp (third u) * (1 + ratio u ^ 3) ≤ exp (third u) * exp (ratio u ^ 3) := by
        have := add_one_le_exp (ratio u ^ 3)
        gcongr
        linarith
    _ = exp (third u + ratio u ^ 3) := (exp_add _ _).symm
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith)

/-- The two ends of a path with at least two rows. -/
theorem ends_bound (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    exp (u / 4 + 5 * u ^ 2 / 32) * (1 + ratio u ^ 3) ≤
      big u / √(1 - u) * (1 - ratio u ^ 3) := by
  have h3 := ratio_cube_le h0 h1
  have h4 := le_log_ends h0 h1
  have h5 : 0 ≤ u ^ 3 := by positivity
  have h6 : u ^ 3 ≤ 1 := pow_le_one₀ h0 (by linarith)
  have h7 : 0 ≤ ratio u ^ 3 := pow_nonneg (ratio_nonneg h0) 3
  have hs : 0 < √(1 - u) := by linarith [le_sqrt_one_sub h1]
  rw [le_log_iff_exp_le (div_pos (big_pos u) hs), exp_add] at h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by linarith))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h8 := add_one_le_exp (u ^ 3 / 9)
  have h9 : 1 + ratio u ^ 3 ≤ (u ^ 3 / 9 + 1) * (1 - ratio u ^ 3) := by nlinarith
  exact h9.trans (mul_le_mul_of_nonneg_right h8 (by linarith))

end SoftConflicts
