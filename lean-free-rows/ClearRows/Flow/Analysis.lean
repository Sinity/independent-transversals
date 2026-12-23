module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The differential inequality

`IneqD n F` is the inequality `4 t (1 - t) F'' + (2 (1 - t) + 4 (n - 1) t) F' ≤ n (n - 1) F` for
`0 < t < 1`. With `K x = cosh x ^ n * F (tanh x ^ 2)` it says that `K'' ≤ n ^ 2 * K` for `x > 0`.

* `ineqD_iff`: the two forms are equivalent.
* `le_of_deriv_le`: the value at zero of a bound for `K''`.
* `IneqD.bound`: if `F 1 = 1`, then `F 0 ≥ 2 / 2 ^ n`, by comparison of `K` with `cosh (n x)`.
* `IneqD.mul`: the inequality for a product, with the sum of the two numbers `n`.
-/

@[expose] public section

namespace ClearRows.Flow

open Polynomial Set Real

/-- The differential inequality (D). -/
def IneqD (n : ℕ) (F : ℝ[X]) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → 4 * t * (1 - t) * F.derivative.derivative.eval t +
    (2 * (1 - t) + 4 * (n - 1) * t) * F.derivative.eval t - n * (n - 1) * F.eval t ≤ 0

/-- The function `F` after the change of variables `t = tanh x ^ 2`. -/
noncomputable def K (n : ℕ) (F : ℝ[X]) (x : ℝ) : ℝ := cosh x ^ n * F.eval (tanh x ^ 2)

/-- The derivative of `K`. -/
noncomputable def K₁ (n : ℕ) (F : ℝ[X]) (x : ℝ) : ℝ :=
  cosh x ^ n * (n * tanh x * F.eval (tanh x ^ 2) +
    2 * tanh x * (1 - tanh x ^ 2) * F.derivative.eval (tanh x ^ 2))

/-- The second derivative of `K`. -/
noncomputable def K₂ (n : ℕ) (F : ℝ[X]) (x : ℝ) : ℝ :=
  n ^ 2 * K n F x + cosh x ^ n * (1 - tanh x ^ 2) *
    (4 * tanh x ^ 2 * (1 - tanh x ^ 2) * F.derivative.derivative.eval (tanh x ^ 2) +
      (2 * (1 - tanh x ^ 2) + 4 * (n - 1) * tanh x ^ 2) * F.derivative.eval (tanh x ^ 2) -
        n * (n - 1) * F.eval (tanh x ^ 2))

variable {n : ℕ} {F : ℝ[X]}

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h0 := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) h0
  rw [show sinh / cosh = tanh from funext fun y ↦ (tanh_eq_sinh_div_cosh y).symm] at h
  refine h.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  field_simp

private lemma hasDerivAt_eval (F : ℝ[X]) (x : ℝ) : HasDerivAt (fun x ↦ F.eval (tanh x ^ 2))
    (F.derivative.eval (tanh x ^ 2) * (2 * tanh x * (1 - tanh x ^ 2))) x := by
  have h := (F.hasDerivAt (tanh x ^ 2)).comp x ((hasDerivAt_tanh x).pow 2)
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_cosh_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ cosh x ^ n) (cosh x ^ n * (n * tanh x)) x := by
  refine ((hasDerivAt_cosh x).pow n).congr_deriv ?_
  have h0 := (cosh_pos x).ne'
  rcases n with _ | n
  · simp
  · rw [tanh_eq_sinh_div_cosh, Nat.add_sub_cancel, pow_succ]
    field_simp

lemma hasDerivAt_K (x : ℝ) : HasDerivAt (K n F) (K₁ n F x) x := by
  refine ((hasDerivAt_cosh_pow n x).mul (hasDerivAt_eval F x)).congr_deriv ?_
  rw [K₁]
  ring

lemma hasDerivAt_K₁ (x : ℝ) : HasDerivAt (K₁ n F) (K₂ n F x) x := by
  have h := hasDerivAt_tanh x
  refine ((hasDerivAt_cosh_pow n x).mul (((h.const_mul (n : ℝ)).mul (hasDerivAt_eval F x)).add
    (((h.const_mul 2).mul ((h.pow 2).const_sub 1)).mul
      (hasDerivAt_eval F.derivative x)))).congr_deriv ?_
  simp only [K₂, K, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

lemma ineqD_iff_K₂ : IneqD n F ↔ ∀ x, 0 < x → K₂ n F x ≤ n ^ 2 * K n F x := by
  have pos (x : ℝ) : 0 < cosh x ^ n * (1 - tanh x ^ 2) :=
    mul_pos (pow_pos (cosh_pos x) n) (sub_pos.mpr (tanh_sq_lt_one x))
  constructor
  · intro h x hx
    have h0 : 0 < tanh x := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)
    rw [K₂, add_le_iff_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos (pos x).le (h _ (by positivity) (tanh_sq_lt_one x))
  · intro h t h0 h1
    have h2 : √t ∈ Ioo 0 1 := ⟨sqrt_pos.mpr h0, by rwa [sqrt_lt' one_pos, one_pow]⟩
    have h3 := h _ (artanh_pos h2)
    rw [K₂, add_le_iff_nonpos_right] at h3
    have h4 := nonpos_of_mul_nonpos_right h3 (pos _)
    rwa [tanh_artanh ⟨by linarith [h2.1], h2.2⟩, sq_sqrt h0.le] at h4

/-- **The second form of the inequality (D).** -/
theorem ineqD_iff : IneqD n F ↔ ∀ x, 0 < x →
    deriv (deriv fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) x ≤
      n ^ 2 * (cosh x ^ n * F.eval (tanh x ^ 2)) := by
  have h1 : deriv (fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) = K₁ n F :=
    funext fun x ↦ (hasDerivAt_K x).deriv
  simp only [h1, (hasDerivAt_K₁ _).deriv]
  exact ineqD_iff_K₂

/-- A bound for the second derivative of `K` at all `x > 0` holds at zero too. -/
theorem le_of_deriv_le {b : ℝ} (h : ∀ x, 0 < x →
    deriv (deriv fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) x ≤
      b * (cosh x ^ n * F.eval (tanh x ^ 2))) :
    n * F.eval 0 + 2 * F.derivative.eval 0 ≤ b * F.eval 0 := by
  have h1 : deriv (fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) = K₁ n F :=
    funext fun x ↦ (hasDerivAt_K x).deriv
  simp only [h1, (hasDerivAt_K₁ _).deriv] at h
  have ct : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt
  have c (F : ℝ[X]) : Continuous fun x ↦ F.eval (tanh x ^ 2) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_eval F x).continuousAt
  have c0 := c F
  have c1 := c F.derivative
  have c2 := c F.derivative.derivative
  have cK : Continuous (K₂ n F) := by
    unfold K₂ K
    fun_prop
  have cb := continuous_const.mul ((continuous_cosh.pow n).mul c0) (f := fun _ ↦ b)
  have h0 := le_of_tendsto_of_tendsto ((cK.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((cb.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) h)
  simp only [K₂, K, Pi.mul_apply, Pi.pow_apply, cosh_zero, tanh_zero, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, one_mul, mul_one,
    zero_add, add_zero] at h0
  linarith

private lemma hasDerivAt_mul (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ ↦ n * x) n x := by
  simpa using (hasDerivAt_id x).const_mul (n : ℝ)

/-- The logarithmic derivative of `K` is at most that of `cosh (n x)`. -/
lemma IneqD.K₁_mul_cosh_le (h : IneqD n F) {x : ℝ} (hx : 0 ≤ x) :
    K₁ n F x * cosh (n * x) ≤ n * K n F x * sinh (n * x) := by
  have d (x : ℝ) : HasDerivAt (fun x ↦ K₁ n F x * cosh (n * x) - n * K n F x * sinh (n * x))
      ((K₂ n F x - n ^ 2 * K n F x) * cosh (n * x)) x := by
    refine (((hasDerivAt_K₁ x).mul (hasDerivAt_mul n x).cosh).sub
      (((hasDerivAt_K x).const_mul (n : ℝ)).mul (hasDerivAt_mul n x).sinh)).congr_deriv ?_
    ring
  have anti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ ↦ (d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(d x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ineqD_iff_K₂.mp h x hx))
        (cosh_pos _).le
  have h1 := anti self_mem_Ici hx hx
  simp only [K₁, tanh_zero, mul_zero, sinh_zero, zero_mul, add_zero, sub_zero] at h1
  exact sub_nonpos.mp h1

/-- **The comparison** of `K` with `cosh (n x)`. -/
theorem IneqD.le_cosh (h : IneqD n F) {x : ℝ} (hx : 0 ≤ x) :
    K n F x ≤ F.eval 0 * cosh (n * x) := by
  have d (x : ℝ) := (hasDerivAt_K (n := n) (F := F) x).div (hasDerivAt_mul n x).cosh
    (cosh_pos (n * x)).ne'
  have anti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ ↦ (d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(d x).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      linear_combination h.K₁_mul_cosh_le (le_of_lt hx)
  have h1 := anti self_mem_Ici hx hx
  simpa [K, div_le_iff₀ (cosh_pos _)] using h1

/-- **The bound.** -/
theorem IneqD.bound (h : IneqD n F) (hn : n ≠ 0) (hF : F.eval 1 = 1) :
    2 / 2 ^ n ≤ F.eval 0 := by
  -- The comparison in terms of `y = exp (-2 x)`, where `x → ∞` becomes `y → 0`.
  have h1 (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ((1 + y) / 2) ^ n * F.eval (((1 - y) / (1 + y)) ^ 2) ≤ F.eval 0 * ((1 + y ^ n) / 2) := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ exp (-x) ^ 2 = y := by
      refine ⟨-log y / 2, by linarith [log_neg hy.1 hy.2], ?_⟩
      rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(-log y / 2) = log y by push_cast; ring,
        exp_log hy.1]
    have e : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 : cosh x * exp (-x) = (1 + exp (-x) ^ 2) / 2 := by
      rw [cosh_eq]
      linear_combination e / 2
    have h3 : tanh x = (1 - exp (-x) ^ 2) / (1 + exp (-x) ^ 2) := by
      rw [tanh_eq_sinh_div_cosh, div_eq_div_iff (cosh_pos x).ne' (by positivity), sinh_eq, cosh_eq]
      linear_combination exp (-x) * e
    have h4 : cosh (n * x) * exp (-x) ^ n = (1 + (exp (-x) ^ 2) ^ n) / 2 := by
      have e' : exp x ^ n * exp (-x) ^ n = 1 := by rw [← mul_pow, e, one_pow]
      rw [cosh_eq, ← mul_neg, exp_natCast_mul, exp_natCast_mul]
      linear_combination e' / 2
    rw [← h2, ← h3, ← h4, mul_pow]
    have h5 := h.le_cosh hx
    rw [K] at h5
    linear_combination exp (-x) ^ n * h5
  have c1 : ContinuousAt (fun y : ℝ ↦ ((1 + y) / 2) ^ n * F.eval (((1 - y) / (1 + y)) ^ 2)) 0 := by
    refine ContinuousAt.mul (by fun_prop) ((F.hasDerivAt _).continuousAt.comp ?_)
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).pow 2
  have c2 : ContinuousAt (fun y : ℝ ↦ F.eval 0 * ((1 + y ^ n) / 2)) 0 := by fun_prop
  have h2 := le_of_tendsto_of_tendsto (c1.tendsto.mono_left nhdsWithin_le_nhds)
    (c2.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) h1)
  simp only [add_zero, sub_zero, div_one, one_pow, hF, mul_one, zero_pow hn, div_pow] at h2
  linear_combination 2 * h2

/-- **The inequality for a product.** -/
theorem IneqD.mul {n₁ n₂ : ℕ} {F₁ F₂ : ℝ[X]} (h₁ : IneqD n₁ F₁) (h₂ : IneqD n₂ F₂)
    (p₁ : ∀ t, 0 ≤ t → 0 ≤ F₁.eval t) (p₂ : ∀ t, 0 ≤ t → 0 ≤ F₂.eval t)
    (d₁ : ∀ t, 0 ≤ t → 0 ≤ F₁.derivative.eval t) (d₂ : ∀ t, 0 ≤ t → 0 ≤ F₂.derivative.eval t) :
    IneqD (n₁ + n₂) (F₁ * F₂) := by
  have bounds {n : ℕ} {F : ℝ[X]} (h : IneqD n F) (p : ∀ t, 0 ≤ t → 0 ≤ F.eval t)
      (d : ∀ t, 0 ≤ t → 0 ≤ F.derivative.eval t) {x : ℝ} (hx : 0 < x) :
      0 ≤ K n F x ∧ 0 ≤ K₁ n F x ∧ K₁ n F x ≤ n * K n F x := by
    have h0 : 0 ≤ tanh x := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr hx.le) (cosh_pos x).le
    have h1 : 0 ≤ 1 - tanh x ^ 2 := (sub_pos.mpr (tanh_sq_lt_one x)).le
    have h2 := p _ (sq_nonneg (tanh x))
    have h3 := d _ (sq_nonneg (tanh x))
    have h4 := cosh_pos x
    have h5 : 0 ≤ K n F x := by unfold K; positivity
    refine ⟨h5, by unfold K₁; positivity, le_of_mul_le_mul_right ?_ (cosh_pos (n * x))⟩
    exact (h.K₁_mul_cosh_le hx.le).trans
      (mul_le_mul_of_nonneg_left (sinh_lt_cosh _).le (by positivity))
  have k : K (n₁ + n₂) (F₁ * F₂) = K n₁ F₁ * K n₂ F₂ := by
    funext x
    simp only [K, Pi.mul_apply, eval_mul, pow_add]
    ring
  have k₁ : K₁ (n₁ + n₂) (F₁ * F₂) = K₁ n₁ F₁ * K n₂ F₂ + K n₁ F₁ * K₁ n₂ F₂ := by
    funext x
    refine (hasDerivAt_K x).unique ?_
    rw [k]
    exact (hasDerivAt_K x).mul (hasDerivAt_K x)
  rw [ineqD_iff_K₂]
  intro x hx
  have k₂ : K₂ (n₁ + n₂) (F₁ * F₂) x = K₂ n₁ F₁ x * K n₂ F₂ x + K₁ n₁ F₁ x * K₁ n₂ F₂ x +
      (K₁ n₁ F₁ x * K₁ n₂ F₂ x + K n₁ F₁ x * K₂ n₂ F₂ x) := by
    refine (hasDerivAt_K₁ x).unique ?_
    rw [k₁]
    exact ((hasDerivAt_K₁ x).mul (hasDerivAt_K x)).add ((hasDerivAt_K x).mul (hasDerivAt_K₁ x))
  obtain ⟨a0, a1, a2⟩ := bounds h₁ p₁ d₁ hx
  obtain ⟨b0, b1, b2⟩ := bounds h₂ p₂ d₂ hx
  have e1 := mul_le_mul_of_nonneg_right (ineqD_iff_K₂.mp h₁ x hx) b0
  have e2 := mul_le_mul_of_nonneg_left (ineqD_iff_K₂.mp h₂ x hx) a0
  have e3 := mul_le_mul a2 b2 b1 (a1.trans a2)
  rw [k₂, k, Pi.mul_apply]
  push_cast
  linear_combination e1 + e2 + 2 * e3

end ClearRows.Flow
