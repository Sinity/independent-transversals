import Weight.Main

/-!
# Empty weights for hard conflicts

In the notation of (1) and (2) of *The ring minimizes weighted sums*,
`count G m (fun _ => 1/t) univ` is Q(1/t) when u = 1 and costs are binary.
-/

open Finset Neutral
open scoped Classical

namespace Weight

/-- Larger solution of ℓ + 1/ℓ = 2 + 1/t for positive t. -/
noncomputable def ell (t : ℝ) : ℝ := root t ^ 2 / t

private theorem roots {t : ℝ} (ht : 0 < t) :
    root t * (root t - 1) = t ∧ 0 < root t := by
  unfold root
  constructor
  · nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 4*t by positivity)]
  · positivity

private theorem other {t : ℝ} (ht : 0 < t) : 1 / ell t = (root t - 1)^2 / t := by
  have h := roots ht
  apply (div_eq_iff (show ell t ≠ 0 from (div_pos (pow_pos h.2 2) ht).ne')).mpr
  rw [ell, div_mul_div_comm, ← mul_pow, mul_comm (root t - 1), h.1, sq, div_self (by positivity)]

theorem ell_spec {t : ℝ} (ht : 0 < t) :
    1 < ell t ∧ ell t + 1 / ell t = 2 + 1/t := by
  obtain ⟨he, hp⟩ := roots ht
  rw [other ht, ell]
  constructor
  · rw [lt_div_iff₀ ht]
    nlinarith
  · field_simp
    nlinarith

theorem ring_scale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ringZ n t = t^n * (ell t ^ n + (1 / ell t) ^ n) := by
  rw [ringZ, other ht, ell, mul_add, ← mul_pow, ← mul_pow,
    mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne', pow_mul, pow_mul]

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ}

theorem count_scale {t : ℝ} (ht : 0 < t) :
    Z G m t = t ^ Fintype.card R * count G m (fun _ => 1/t) univ := by
  rw [Z, count, count, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [weight, weight, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [ht.ne']

/-- Theorem 1.2 B through 9/2 in empty weights for every nonempty finite row type. -/
theorem hard_le [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hu : t ≤ 9/2) :
    let n := Fintype.card R
    ell t ^ n + (1 / ell t) ^ n ≤ count G m (fun _ => 1/t) univ := by
  have hb := ringZ_le_Z hG ht.le hu
  rw [count_scale ht, ring_scale _ ht] at hb
  exact (mul_le_mul_iff_right₀ (pow_pos ht (Fintype.card R))).mp hb

/-- Theorem 1.2 B through 9/2 in empty weights, including equality. -/
theorem hard_bound (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 9/2) :
    let n := Fintype.card R
    let q := count G m (fun _ => 1/t) univ
    let b := ell t ^ n + (1 / ell t) ^ n
    b ≤ q ∧ (q = b ↔ ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G m p) := by
  haveI : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have he : Z G m t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G m p :=
    total_ring_eq_iff hG hn ht hu
  have hp := pow_pos ht (Fintype.card R)
  rw [count_scale ht, ring_scale _ ht, mul_right_inj' hp.ne'] at he
  exact ⟨hard_le hG ht hu, he⟩

/-- Stability for binary conflicts, weaker than the line through 4.54 in Theorem 1.3. -/
theorem hard_stability (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 9/2) :
    let n := Fintype.card R
    defect G m / 1000 ≤ Real.log (count G m (fun _ => 1/t) univ /
      (ell t ^ n + (1 / ell t) ^ n)) := by
  haveI : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hp : 0 < t := by linarith
  have hs := ringZ_mul_exp_le hG hn ht hu
  have hq : 0 < Z G m t / ringZ (Fintype.card R) t :=
    div_pos (Z_pos hG.nonneg hp.le) (ringZ_pos hp.le)
  have he : defect G m / 1000 ≤ Real.log (Z G m t / ringZ (Fintype.card R) t) := by
    rw [← Real.exp_le_exp, Real.exp_log hq, le_div_iff₀ (ringZ_pos hp.le), mul_comm]
    exact hs
  rw [count_scale hp, ring_scale _ hp, mul_div_mul_left _ _ (pow_pos hp _).ne'] at he
  exact he

end Weight
