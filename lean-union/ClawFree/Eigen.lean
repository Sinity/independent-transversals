module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A symmetric matrix with one positive eigenvalue

Let `A` be a symmetric matrix with positive entries, `w` a positive vector and `P = A w`. Suppose
that `∑ x (A x) ≤ ∑ (w / P) (A x) ^ 2` for all vectors `x`. Then `∑ x (A x) ≤ 0` for all `x` with
`∑ x P = 0`.

For an eigenvector, `A x = l (P / w) x`, the assumption says `l ≤ l ^ 2`, so `l ≤ 0` or `l ≥ 1`. As
the entries of `A` are positive, `l ≥ 1` holds only for the multiples of `w`.
-/

public section

namespace ClawFree

open Finset

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {w P : ι → ℝ}

private theorem eigenvalue_nonpos_or (pos : ∀ r q, 0 < A r q) (hw : ∀ r, 0 < w r)
    (hP : ∀ r, ∑ q, A r q * w q = P r)
    (star : ∀ x : ι → ℝ, ∑ r, x r * ∑ q, A r q * x q ≤ ∑ r, w r / P r * (∑ q, A r q * x q) ^ 2)
    {x : ι → ℝ} {l : ℝ} (hx : ∀ r, w r * ∑ q, A r q * x q = l * (P r * x r)) :
    l ≤ 0 ∨ ∃ m, ∀ r, x r = m * w r := by
  by_cases h0 : ∀ r, x r = 0
  · exact .inr ⟨0, fun r ↦ by rw [h0, zero_mul]⟩
  push Not at h0
  obtain ⟨r₀, hr₀⟩ := h0
  have hP0 : ∀ r, 0 < P r := fun r ↦ by
    rw [← hP]
    exact sum_pos (fun q _ ↦ mul_pos (pos r q) (hw q)) ⟨r₀, mem_univ _⟩
  have hAx : ∀ r, ∑ q, A r q * x q = l * (P r * x r) / w r := fun r ↦ by
    rw [← hx, mul_div_cancel_left₀ _ (hw r).ne']
  have hE : 0 < ∑ r, P r * x r ^ 2 / w r :=
    sum_pos' (fun r _ ↦ div_nonneg (mul_nonneg (hP0 r).le (sq_nonneg _)) (hw r).le)
      ⟨r₀, mem_univ _, div_pos (mul_pos (hP0 r₀) (by positivity)) (hw r₀)⟩
  have hsq : l ≤ l ^ 2 := by
    have h := star x
    have h1 : ∑ r, x r * ∑ q, A r q * x q = l * ∑ r, P r * x r ^ 2 / w r := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ ↦ by rw [hAx]; ring
    have h2 : ∑ r, w r / P r * (∑ q, A r q * x q) ^ 2 = l ^ 2 * ∑ r, P r * x r ^ 2 / w r := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have := (hP0 r).ne'
      have := (hw r).ne'
      rw [hAx]
      field_simp
    rw [h1, h2] at h
    exact le_of_mul_le_mul_right h hE
  by_cases hl : l ≤ 0
  · exact .inl hl
  have hl : 1 ≤ l := by nlinarith
  obtain ⟨r, -, hr⟩ := exists_max_image univ (fun r ↦ |x r| / w r) ⟨r₀, mem_univ _⟩
  obtain ⟨m, hm⟩ : ∃ m, m = |x r| / w r := ⟨_, rfl⟩
  have hle : ∀ q, |x q| ≤ m * w q := fun q ↦ by
    rw [← div_le_iff₀ (hw q), hm]
    exact hr q (mem_univ q)
  have hm0 : 0 ≤ m := hm ▸ div_nonneg (abs_nonneg _) (hw r).le
  obtain ⟨e, he, her⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * x r = m * w r := by
    rw [hm, div_mul_cancel₀ _ (hw r).ne']
    rcases abs_choice (x r) with h | h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
  have hnonneg : ∀ q ∈ univ, 0 ≤ A r q * (m * w q - e * x q) := fun q _ ↦ by
    refine mul_nonneg (pos r q).le (sub_nonneg.mpr (le_trans ?_ (hle q)))
    rcases he with rfl | rfl
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  have hsum : ∑ q, A r q * (m * w q - e * x q) = m * P r * (1 - l) := by
    have h1 : ∑ q, A r q * (m * w q - e * x q) =
        m * ∑ q, A r q * w q - e * ∑ q, A r q * x q := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ ↦ by ring
    have h2 : e * (l * (P r * x r) / w r) = l * P r * (e * x r) / w r := by ring
    rw [h1, hP, hAx, h2, her]
    have := (hw r).ne'
    field_simp
  have hzero : ∑ q, A r q * (m * w q - e * x q) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnonneg)
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm0 (hP0 r).le) (by linarith)
  refine .inr ⟨e * m, fun q ↦ ?_⟩
  have h := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hzero q
    (mem_univ q))).resolve_left (pos r q).ne'
  rcases he with rfl | rfl <;> linarith

/-- The form `∑ x (A x)` is not positive on the vectors with `∑ x P = 0`. -/
theorem sum_mul_sum_nonpos (symm : ∀ r q, A r q = A q r) (pos : ∀ r q, 0 < A r q)
    (hw : ∀ r, 0 < w r) (hP : ∀ r, ∑ q, A r q * w q = P r)
    (star : ∀ x : ι → ℝ, ∑ r, x r * ∑ q, A r q * x q ≤ ∑ r, w r / P r * (∑ q, A r q * x q) ^ 2)
    {x : ι → ℝ} (hx : ∑ r, x r * P r = 0) : ∑ r, x r * ∑ q, A r q * x q ≤ 0 := by
  classical
  have hP0 : ∀ r, 0 < P r := fun r ↦ by
    rw [← hP]
    exact sum_pos (fun q _ ↦ mul_pos (pos r q) (hw q)) ⟨r, mem_univ _⟩
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, ∀ r, s r = √(w r / P r) := ⟨_, fun _ ↦ rfl⟩
  have hs0 : ∀ r, 0 < s r := fun r ↦ hs r ▸ Real.sqrt_pos.mpr (div_pos (hw r) (hP0 r))
  have hss : ∀ r, s r * s r * P r = w r := fun r ↦ by
    rw [hs, Real.mul_self_sqrt (div_pos (hw r) (hP0 r)).le, div_mul_cancel₀ _ (hP0 r).ne']
  let S : Matrix ι ι ℝ := fun r q ↦ s r * A r q * s q
  have hS : S.IsHermitian := Matrix.IsHermitian.ext fun r q ↦ by
    simp only [S, star_trivial, symm r q]
    ring
  let e : ι → ι → ℝ := fun i r ↦ hS.eigenvectorBasis i r
  have heig : ∀ i r, ∑ q, S r q * e i q = hS.eigenvalues i * e i r := fun i r ↦
    congrFun (hS.mulVec_eigenvectorBasis i) r
  have hexp : ∀ y z : ι → ℝ, ∑ r, y r * z r = ∑ i, (∑ r, y r * e i r) * ∑ r, e i r * z r := by
    intro y z
    have h := hS.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    rw [sum_congr rfl fun r _ ↦ mul_comm (y r) (z r), ← h]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [e, mul_comm]
  let y : ι → ℝ := fun r ↦ x r / s r
  have hxy : ∀ r, s r * y r = x r := fun r ↦ mul_div_cancel₀ _ (hs0 r).ne'
  have hform : ∑ r, x r * ∑ q, A r q * x q = ∑ r, y r * ∑ q, S r q * y q := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← hxy r, ← hxy q]
    simp only [S]
    ring
  rw [hform, hexp]
  refine sum_nonpos fun i _ ↦ ?_
  have h1 : ∑ r, e i r * ∑ q, S r q * y q = hS.eigenvalues i * ∑ r, y r * e i r := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    calc ∑ r, e i r * (S r q * y q) = y q * ∑ r, S q r * e i r := by
          rw [mul_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          simp only [S, symm r q]
          ring
      _ = hS.eigenvalues i * (y q * e i q) := by rw [heig]; ring
  rw [h1]
  have h2 : ∀ r, w r * ∑ q, A r q * (s q * e i q) =
      hS.eigenvalues i * (P r * (s r * e i r)) := by
    intro r
    have h : s r * ∑ q, A r q * (s q * e i q) = hS.eigenvalues i * e i r := by
      rw [← heig, mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      simp only [S]
      ring
    calc w r * ∑ q, A r q * (s q * e i q)
        = s r * P r * (s r * ∑ q, A r q * (s q * e i q)) := by rw [← hss r]; ring
      _ = _ := by rw [h]; ring
  rcases eigenvalue_nonpos_or pos hw hP star h2 with h | ⟨m, hm⟩
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (∑ r, y r * e i r))]
  · have h3 : ∑ r, y r * e i r = 0 := by
      calc ∑ r, y r * e i r = ∑ r, m * (x r * P r) := by
            refine sum_congr rfl fun r _ ↦ ?_
            have h4 : s r * (y r * e i r) = s r * (m * (x r * P r)) := by
              calc s r * (y r * e i r) = y r * (s r * e i r) := by ring
                _ = y r * (m * (s r * s r * P r)) := by rw [hm, hss]
                _ = s r * (m * (s r * y r * P r)) := by ring
                _ = _ := by rw [hxy]
            exact mul_left_cancel₀ (hs0 r).ne' h4
        _ = 0 := by rw [← mul_sum, hx, mul_zero]
    rw [h3, zero_mul]

end ClawFree
