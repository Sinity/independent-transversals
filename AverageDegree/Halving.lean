module

public import AverageDegree.Sampling
public import AverageDegree.Induction

/-!
# Sampling down to a fixed size

Repeated sampling to half the size turns rows of any size `r` into rows of a fixed size `m`. A step
to size `s` has error `s ^ (-1/4)`, and these errors form a geometric series.
-/

namespace AverageDegree
open Finset Real Filter Topology Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

/-- Error of the sampling step to size `s`. -/
def err (s : ℕ) : ℝ := (s : ℝ) ^ (-(1 / 4) : ℝ)

theorem err_pow {s : ℕ} (hs : 0 < s) : err s ^ 4 * s = 1 := by
  have h : (0 : ℝ) < s := by exact_mod_cast hs
  rw [err, ← rpow_natCast, ← rpow_mul h.le]
  norm_num [rpow_neg_one]
  field_simp

theorem err_pos {s : ℕ} (hs : 0 < s) : 0 < err s := rpow_pos_of_pos (by exact_mod_cast hs) _

theorem tendsto_err : Tendsto err atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem err_two_mul_le {s : ℕ} (hs : 0 < s) : err (2 * s) ≤ 17 / 20 * err s := by
  have h1 := err_pow hs
  have h2 := err_pow (Nat.mul_pos two_pos hs)
  have p1 := err_pos hs
  have p2 := err_pos (Nat.mul_pos two_pos hs)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  by_contra hlt
  push Not at hlt
  have h3 : (17 / 20 * err s) ^ 4 < err (2 * s) ^ 4 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have h4 : (17 / 20 * err s) ^ 4 * (2 * s) < 1 := by
    rw [← h2]; push_cast; exact mul_lt_mul_of_pos_right h3 (by positivity)
  have h5 : (17 / 20 * err s) ^ 4 * (2 * s) = 2 * (17 / 20) ^ 4 * (err s ^ 4 * s) := by ring
  rw [h5, h1] at h4
  norm_num at h4

/-- One sampling step, with all constants chosen. -/
theorem sampling_step {M : ℝ} (hM : 1 ≤ M) : ∃ s₀ : ℕ, 0 < s₀ ∧
    ∀ s ≥ s₀, ∀ r : ℕ, 0 < r → r ≤ 2 * s →
    ∀ (ι : Type) [Fintype ι] (G : SimpleGraph (ι × Fin r)), RowFree G →
    ∀ μ₁ μ₂ μ₃ Q : ℝ, μ₁ ≤ M → (∀ v, (deg G v : ℝ) ≤ μ₁ * r) →
    (∀ v j, (ldeg G v j : ℝ) ≤ μ₂ * r) → (∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ μ₃ * r * r) → 0 ≤ Q →
    (∀ G' : SimpleGraph (ι × Fin s), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (μ₁ + err s) * s) → (∀ v j, (ldeg G' v j : ℝ) ≤ (μ₂ + err s) * s) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (μ₃ + 2 * err s) * s * s) → Q ≤ count G') →
    exp (-(1 / s)) ^ Fintype.card ι * Q ≤ ((s : ℝ) / r) ^ Fintype.card ι * count G := by
  -- the tail `exp (-err s ^ 2 * s / (48 M ^ 2))` beats powers of `s`
  have tail : Tendsto (fun s : ℕ => (s : ℝ) ^ (4 : ℝ) *
      exp (-(1 / (48 * M ^ 2)) * (s : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 (1 / (48 * M ^ 2))
      (by positivity)).comp
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop)
    refine h1.congr fun s => ?_
    simp only [Function.comp]
    rw [← rpow_mul (Nat.cast_nonneg s)]; norm_num
  have ev1 := tail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (8 * M + 1)) by positivity))
  have ev2 := tendsto_err.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * M) by positivity))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨max s₀ 2, by positivity, fun s hs r hr hrs ι _ G hrow μ₁ μ₂ μ₃ Q hμ h₁ h₂ h₃ hQ0 hQ => ?_⟩
  obtain ⟨hs1, hs2⟩ := max_le_iff.mp hs
  obtain ⟨t1, t2⟩ := hs₀ s hs1
  have hs0 : 0 < s := by omega
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hsP : (0 : ℝ) < s := by linarith
  have e0 := err_pos hs0
  have e4 := err_pow hs0
  have hM0 : 0 < M := by linarith
  have e1 : err s ≤ 1 := t2.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hrR : (r : ℝ) ≤ 2 * s := by exact_mod_cast hrs
  have hsq : err s ^ 2 * s = (s : ℝ) ^ (1 / 2 : ℝ) := by
    rw [err, ← rpow_natCast, ← rpow_mul hsP.le]
    nth_rw 2 [← rpow_one (s : ℝ)]
    rw [← rpow_add hsP]; norm_num
  have h1 : 1 / (s : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hexp : exp (1 / (s : ℝ) ^ 2) - 1 ≤ 2 * (1 / (s : ℝ) ^ 2) := by
    have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
      (show |1 / (s : ℝ) ^ 2| ≤ 1 by rwa [abs_of_nonneg (by positivity)]))
    have : (1 / (s : ℝ) ^ 2) ^ 2 ≤ 1 / (s : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) h1
    linarith
  -- `1 / s ^ 2 = err s ^ 8` is much smaller than `err s`
  have hinv : 1 / (s : ℝ) ^ 2 = err s ^ 8 := by
    rw [div_eq_iff (by positivity)]
    calc (1 : ℝ) = (err s ^ 4 * s) ^ 2 := by rw [e4]; norm_num
      _ = _ := by ring
  have hsmall : 2 * err s ^ 8 * M ≤ err s / 2 := by
    have a1 : err s ^ 8 ≤ err s ^ 2 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
    have a2 : err s * M ≤ 1 / 4 := by
      rw [lt_div_iff₀ (by positivity)] at t2; linarith
    nlinarith
  set z : ℝ := err s / (12 * M) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]; linarith
  have hq : exp (-(err s / 2 * z / 2) * s / M) =
      exp (-(1 / (48 * M ^ 2)) * (s : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← hsq, hz]; congr 1; field_simp; norm_num
  set q := exp (-(1 / (48 * M ^ 2)) * (s : ℝ) ^ (1 / 2 : ℝ))
  have hq4 : q * (2 * (8 * M + 1) * s ^ 4) < 1 := by
    have : (s : ℝ) ^ (4 : ℝ) = s ^ 4 := by exact_mod_cast rpow_natCast (s : ℝ) 4
    rw [this, lt_div_iff₀ (by positivity)] at t1; linarith
  have hs2' : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have hq0 : 0 < q := exp_pos _
  have := sampling (s := s) hr hrow (η := err s) (h := 1 / (s : ℝ) ^ 2) (z := z) (q := q) hM hμ
    h₁ h₂ h₃ e0.le (by positivity) h1
    ((mul_le_mul_of_nonneg_right hexp hM0.le).trans (by rw [hinv]; exact hsmall)) hz0.le (by
      have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
        (show |z| ≤ 1 by rwa [abs_of_pos hz0]))
      calc _ ≤ 3 * M * z ^ 2 := by gcongr
        _ = _ := by rw [hz]; field_simp; norm_num) hq.le (by
      have : (1 : ℝ) ≤ 2 * (8 * M + 1) * s ^ 4 := by
        nlinarith [pow_le_pow_left₀ (by norm_num) hs2' 2]
      nlinarith) (by
      have a1 : 2 * M * (r : ℝ) ^ 2 + 1 ≤ (8 * M + 1) * s ^ 2 := by
        have : (r : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by gcongr
        nlinarith
      have a2 := mul_le_mul_of_nonneg_left a1 hq0.le
      refine a2.trans ?_
      rw [div_div, le_div_iff₀ (by positivity)]
      calc _ = q * (2 * (8 * M + 1) * s ^ 4) := by ring
        _ ≤ 1 := hq4.le) hQ0 hQ
  rwa [show 1 / (s : ℝ) ^ 2 * s = 1 / s by field_simp] at this

/-- Sampling from size `m * 2 ^ j` down to size `m`. -/
private theorem iterate {M : ℝ} {m : ℕ} (hm : 0 < m)
    (step : ∀ s ≥ m, ∀ r : ℕ, 0 < r → r ≤ 2 * s →
      ∀ (ι : Type) [Fintype ι] (G : SimpleGraph (ι × Fin r)), RowFree G →
      ∀ μ₁ μ₂ μ₃ Q : ℝ, μ₁ ≤ M → (∀ v, (deg G v : ℝ) ≤ μ₁ * r) →
      (∀ v j, (ldeg G v j : ℝ) ≤ μ₂ * r) → (∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ μ₃ * r * r) → 0 ≤ Q →
      (∀ G' : SimpleGraph (ι × Fin s), RowFree G' →
        (∀ v, (deg G' v : ℝ) ≤ (μ₁ + err s) * s) →
        (∀ v j, (ldeg G' v j : ℝ) ≤ (μ₂ + err s) * s) →
        (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (μ₃ + 2 * err s) * s * s) → Q ≤ count G') →
      exp (-(1 / s)) ^ Fintype.card ι * Q ≤ ((s : ℝ) / r) ^ Fintype.card ι * count G)
    (ι : Type) [Fintype ι] {Q : ℝ} (hQ0 : 0 ≤ Q) (j : ℕ) :
    ∀ (r : ℕ), r = m * 2 ^ j → ∀ (G : SimpleGraph (ι × Fin r)), RowFree G → ∀ μ₁ μ₂ μ₃ : ℝ,
    μ₁ + 20 / 3 * err m * (1 - (17 / 20) ^ j) ≤ M →
    (∀ v, (deg G v : ℝ) ≤ μ₁ * r) →
    (∀ v i, (ldeg G v i : ℝ) ≤ μ₂ * r) →
    (∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ μ₃ * r * r) →
    (∀ G' : SimpleGraph (ι × Fin m), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (μ₁ + 20 / 3 * err m * (1 - (17 / 20) ^ j)) * m) →
      (∀ v i, (ldeg G' v i : ℝ) ≤ (μ₂ + 20 / 3 * err m * (1 - (17 / 20) ^ j)) * m) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤
        (μ₃ + 2 * (20 / 3 * err m * (1 - (17 / 20) ^ j))) * m * m) → Q ≤ count G') →
    (exp (-(2 / m * (1 - (1 / 2) ^ j))) * 2 ^ j) ^ Fintype.card ι * Q ≤ count G := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have herr (j : ℕ) : err (m * 2 ^ j) ≤ err m * (17 / 20) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := err_two_mul_le (show 0 < m * 2 ^ j by positivity)
      rw [show m * 2 ^ (j + 1) = 2 * (m * 2 ^ j) by ring, pow_succ]
      linarith
  induction j with
  | zero =>
    intro r hr G hrow μ₁ μ₂ μ₃ _ h₁ h₂ h₃ hQ
    obtain rfl : r = m := by simpa using hr
    simp only [pow_zero, mul_one, sub_self, mul_zero, add_zero, neg_zero, exp_zero, one_pow,
      one_mul] at *
    exact hQ G hrow h₁ h₂ h₃
  | succ j ih =>
    intro r hr G hrow μ₁ μ₂ μ₃ hμ h₁ h₂ h₃ hQ
    set s := m * 2 ^ j with hs
    have hs0 : 0 < s := by positivity
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
    have hp : (0 : ℝ) < (17 / 20 : ℝ) ^ j := by positivity
    have hp1 : (17 / 20 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hem := err_pos hm
    have he := herr j
    have hT : 20 / 3 * err m * (1 - (17 / 20) ^ (j + 1)) =
        20 / 3 * err m * (1 - (17 / 20) ^ j) + err m * (17 / 20) ^ j := by ring
    have hT0 : 0 ≤ 20 / 3 * err m * (1 - (17 / 20 : ℝ) ^ j) :=
      mul_nonneg (by positivity) (by linarith)
    replace hr : r = 2 * s := by rw [hr, hs]; ring
    have key := step s (Nat.le_mul_of_pos_right m (by positivity)) r (by omega) hr.le
      ι G hrow μ₁ μ₂ μ₃
      ((exp (-(2 / m * (1 - (1 / 2) ^ j))) * 2 ^ j) ^ Fintype.card ι * Q)
      (by rw [hT] at hμ; nlinarith) h₁ h₂ h₃ (by positivity) (fun G' hrow' h₁' h₂' h₃' =>
        ih s rfl G' hrow' (μ₁ + err s) (μ₂ + err s) (μ₃ + 2 * err s) (by rw [hT] at hμ; linarith)
          h₁' h₂' h₃' fun G'' hrow'' a₁ a₂ a₃ => hQ G'' hrow''
            (fun v => (a₁ v).trans (by gcongr ?_ * _; rw [hT]; linarith))
            (fun v i => (a₂ v i).trans (by gcongr ?_ * _; rw [hT]; linarith))
            (fun i => (a₃ i).trans (by gcongr ?_ * _ * _; rw [hT]; linarith)))
    have e1 : ((s : ℝ) / r) ^ Fintype.card ι = 1 / 2 ^ Fintype.card ι := by
      rw [hr, ← one_div_pow]; congr 1; push_cast; field_simp
    rw [e1, one_div_mul_eq_div, le_div_iff₀ (by positivity), ← mul_assoc] at key
    refine le_trans (le_of_eq ?_) key
    rw [mul_right_comm, ← mul_pow, ← mul_pow]
    congr 2
    have e2 : (2 : ℝ) / m * (1 - (1 / 2) ^ (j + 1)) =
        1 / s + 2 / m * (1 - (1 / 2) ^ j) := by
      rw [hs]; push_cast
      rw [one_div_pow, one_div_pow]
      field_simp; ring
    rw [e2, neg_add, exp_add, pow_succ]
    ring

/-- From rows of any size `r` to rows of a fixed large size `m`. -/
theorem sample_down {M : ℝ} (hM : 1 ≤ M) : ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ r : ℕ, 0 < r →
    ∀ (ι : Type) [Fintype ι] (G : SimpleGraph (ι × Fin r)), RowFree G →
    ∀ μ₁ μ₂ μ₃ Q : ℝ, μ₁ + 7 * err m ≤ M → (∀ v, (deg G v : ℝ) ≤ μ₁ * r) →
    (∀ v j, (ldeg G v j : ℝ) ≤ μ₂ * r) → (∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ μ₃ * r * r) → 0 ≤ Q →
    (∀ G' : SimpleGraph (ι × Fin m), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (μ₁ + 7 * err m) * m) →
      (∀ v j, (ldeg G' v j : ℝ) ≤ (μ₂ + 7 * err m) * m) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (μ₃ + 14 * err m) * m * m) → Q ≤ count G') →
    (exp (-(3 / m)) * (r / m)) ^ Fintype.card ι * Q ≤ count G := by
  obtain ⟨s₀, hs₀, step⟩ := sampling_step hM
  refine ⟨s₀, hs₀, fun m hm r hr ι _ G hrow μ₁ μ₂ μ₃ Q hμ h₁ h₂ h₃ hQ0 hQ => ?_⟩
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ : ∃ j, r ≤ 2 ^ j := ⟨r, Nat.lt_two_pow_self.le⟩
  set s := m * 2 ^ j with hs
  have hsm : m ≤ s := Nat.le_mul_of_pos_right m (by positivity)
  have hsr : r ≤ s := hj.trans (Nat.le_mul_of_pos_left _ hm0)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hr.trans_le hsr
  have hem := err_pos hm0
  have hp : (0 : ℝ) < (17 / 20 : ℝ) ^ j := by positivity
  have hes : err s ≤ err m * (17 / 20) ^ j := by
    clear_value s
    subst hs
    clear * - hm0
    induction j with
    | zero => simp
    | succ j ih =>
      have := err_two_mul_le (show 0 < m * 2 ^ j by positivity)
      rw [show m * 2 ^ (j + 1) = 2 * (m * 2 ^ j) by ring, pow_succ]
      linarith
  have hsum : err s + 20 / 3 * err m * (1 - (17 / 20) ^ j) ≤ 7 * err m := by nlinarith
  have hp1 : (17 / 20 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hT0 : 0 ≤ 20 / 3 * err m * (1 - (17 / 20 : ℝ) ^ j) :=
    mul_nonneg (by positivity) (by linarith)
  have hes0 := err_pos (hr.trans_le hsr)
  have key := step s (hm.trans hsm) r hr (by omega) ι G hrow μ₁ μ₂ μ₃
    ((exp (-(2 / m * (1 - (1 / 2) ^ j))) * 2 ^ j) ^ Fintype.card ι * Q) (by linarith) h₁ h₂ h₃
    (by positivity) (fun G' hrow' h₁' h₂' h₃' =>
      iterate (M := M) hm0 (fun s hs => step s (hm.trans hs)) ι hQ0 j s rfl G' hrow' (μ₁ + err s)
        (μ₂ + err s) (μ₃ + 2 * err s) (by linarith) h₁' h₂' h₃' fun G'' hrow'' a₁ a₂ a₃ =>
          hQ G'' hrow''
            (fun v => (a₁ v).trans (by gcongr ?_ * _; linarith))
            (fun v i => (a₂ v i).trans (by gcongr ?_ * _; linarith))
            (fun i => (a₃ i).trans (by gcongr ?_ * _ * _; linarith)))
  have e1 : ((s : ℝ) / r) ^ Fintype.card ι * count G =
      count G / ((r : ℝ) / s) ^ Fintype.card ι := by
    rw [div_pow, div_pow]; field_simp
  rw [e1, le_div_iff₀ (by positivity), ← mul_assoc] at key
  refine le_trans ?_ key
  rw [mul_right_comm, ← mul_pow, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hQ0
  have e2 : exp (-(1 / (s : ℝ))) * (exp (-(2 / m * (1 - (1 / 2) ^ j))) * 2 ^ j) * (r / s) =
      exp (-(1 / (s : ℝ)) + -(2 / m * (1 - (1 / 2) ^ j))) * (r / m) := by
    rw [exp_add, hs]; push_cast; field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  have e3 : 1 / (s : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hmR (by exact_mod_cast hsm)
  have e4 : 2 / (m : ℝ) * (1 - (1 / 2) ^ j) ≤ 2 / m :=
    mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) < (1 / 2) ^ j by positivity])
  have e5 : 3 / (m : ℝ) = 1 / m + 2 / m := by ring
  linarith

end
end AverageDegree
