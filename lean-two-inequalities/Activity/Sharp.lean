import Activity.Gadget
import Activity.Main
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The threshold is exact

Above the threshold a finite tree of rows with three labels each has a root whose occupancy is
strictly below the infinite-ring value.
-/

open Finset Filter Topology
open scoped Classical
namespace Neutral

/-- Reciprocal avoidance along a path of rows. -/
noncomputable def iter (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 1/(z + (2-1)/iter z n)

theorem iter_pos {z : ℝ} (hz : 0 < z) (n : ℕ) : 0 < iter z n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [iter]; norm_num; positivity

theorem gad_iter {z : ℝ} (hz : 0 < z) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : Gad q 1 z 1 (iter z n) := by
  induction n with
  | zero => exact (gad_empty q z).mono zero_le_one zero_le_one
  | succ n ih => exact ih.cone hz (iter_pos hz n) hq hq zero_le_one le_rfl

/-- The path values converge to the fixed point. -/
theorem iter_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (iter (1/(p*(1+p)))) atTop (𝓝 (1+p)) := by
  set z := 1/(p*(1+p)) with hz
  have hz0 : 0 < z := by positivity
  have hv : z * (1+p) + 1 = (1+p)/p := by rw [hz]; field_simp
  have step (n : ℕ) : |iter z (n+1) - (1+p)| ≤ p/(1+p) * |iter z n - (1+p)| := by
    have hX := iter_pos hz0 n
    have h1 : 1 < z * iter z n + 1 := by linarith [mul_pos hz0 hX]
    have e : iter z (n+1) - (1+p) =
        p/(1+p) * ((iter z n - (1+p)) / (z * iter z n + 1)) := by
      rw [iter]
      generalize iter z n = X at *
      have : z * X + 1 ≠ 0 := by linarith
      rw [hz] at this ⊢
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < p/(1+p)), abs_div,
      abs_of_pos (by linarith : 0 < z * iter z n + 1)]
    exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) h1.le) (by positivity)
  have bound (n : ℕ) : |iter z n - (1+p)| ≤ (p/(1+p))^n * |iter z 0 - (1+p)| := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (step n).trans ?_
      rw [pow_succ, mul_comm ((p/(1+p))^n), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) bound ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := p/(1+p)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)).mul_const |iter z 0 - (1+p)|
  simpa using this

/-- Above the threshold a finite gadget exceeds the reciprocal avoidance `1+p`. -/
theorem exists_large {p : ℝ} (hp : 0 < p) (h : Real.log (1+p) < rate p) :
    ∃ X, ∃ q : ℕ, 1 ≤ q ∧ 1+p < X ∧ Gad q q (1/(p*(1+p))) 1 X := by
  set z := 1/(p*(1+p)) with hz
  have hz0 : 0 < z := by positivity
  have hv : 0 < 1+p := by linarith
  -- first the number of rows met by a root label
  let g : ℕ → ℝ := fun q => (1/(q:ℝ)) / (z + (2-1/(q:ℝ))/(1+p))
  have hinv : Tendsto (fun q : ℕ => 1/(q:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hg : Tendsto (fun q : ℕ => (q:ℝ) * g q) atTop (𝓝 (rate p)) := by
    have h1 : Tendsto (fun q : ℕ => 1/(z + (2-1/(q:ℝ))/(1+p))) atTop
        (𝓝 (1/(z + (2-0)/(1+p)))) := by
      refine Tendsto.div tendsto_const_nhds (((tendsto_const_nhds.sub hinv).div_const _).const_add _) ?_
      norm_num
      positivity
    have e : 1/(z + (2-0)/(1+p)) = rate p := by
      rw [hz]; unfold rate; field_simp; ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have : (q:ℝ) ≠ 0 := by positivity
    simp only [g]
    rw [← mul_div_assoc, mul_one_div_cancel this]
  have hexp := Real.tendsto_one_add_pow_exp_of_tendsto hg
  have hlt : 1+p < Real.exp (rate p) := (Real.log_lt_iff_lt_exp hv).mp h
  obtain ⟨q, hq, hq0⟩ := ((hexp.eventually (lt_mem_nhds hlt)).and (eventually_gt_atTop 0)).exists
  -- then the depth
  have hq1 : 1/(q:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hq0
  have hq2 : 0 < 1/(q:ℝ) := by positivity
  have hden : 0 < z + (2-1/(q:ℝ))/(1+p) := by
    have : 0 < 2 - 1/(q:ℝ) := by linarith
    positivity
  have hit : Tendsto (fun n => (1 + (1/(q:ℝ)) / (z + (2-1/(q:ℝ))/iter z n))^q) atTop
      (𝓝 ((1 + g q)^q)) :=
    ((tendsto_const_nhds.div ((tendsto_const_nhds.div (iter_tendsto hp) hv.ne').const_add _)
      hden.ne').const_add _).pow q
  obtain ⟨n, hn⟩ := (hit.eventually (lt_mem_nhds hq)).exists
  refine ⟨_, q, hq0, hn, ?_⟩
  have := ((gad_iter hz0 hq0 n).cone hz0 (iter_pos hz0 n) hq0 hq0 hq2.le hq1).pow q
  rwa [mul_one_div_cancel (by positivity), mul_one] at this

/-- A gadget with large reciprocal avoidance gives a full system violating the row bound. -/
theorem violation_of_gad {t : ℝ} (ht : 0 < t) {q c : ℕ} (hq : 1 ≤ q) (hcq : c ≤ q) {X : ℝ}
    (hX : 1 + par t < X) (hG : Gad q c (1/t) 1 X) :
    ∃ (R : Type) (_ : Fintype R) (G : SimpleGraph (V R)) (m : V R → ℝ) (i : R),
      IsSystem G m ∧ Capped q G m ∧ occupancy G m t i < 1 - 1/√(1+4*t) := by
  obtain ⟨hp, h1, h2, h3⟩ := par_spec ht
  obtain ⟨R, _, G, m, S, s, i, k, p, n, c⟩ := hG
  have hX0 : 0 < X := by linarith
  have hsys := isSystem_cone s i k le_rfl zero_le_one
  refine ⟨Option (R ⊕ R), inferInstance, _, _, none, hsys, capped_cone i p n hcq hq _, ?_⟩
  have hz : 0 < 1/t := by positivity
  have hC' : 0 < FreeLabel.count G (off S m) (fun _ => 1/t) univ :=
    FreeLabel.count_pos (off_nonneg s.nonneg S) (fun _ => hz) _
  rw [occupancy_eq hsys.nonneg ht, count_links, count_cone _ _ _ _ _ _ (by simp), count_union, c]
  simp only [notMem_erase, ite_false, zero_mul, sum_const_zero, add_zero, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize FreeLabel.count G (off S m) (fun _ => 1/t) univ = C at hC'
  refine sub_lt_sub_left ?_ _
  have hs : 0 < √(1+4*t) := by rw [← h2]; linarith
  have e : 1/t * (X * C * (X * C)) / (1/t * (X * C)^2 + (1 + (1 - 0)) * (X * C * C)) =
      X/(X + 2*t) := by
    field_simp
    ring
  rw [e, ← h2, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hp (sub_pos.mpr hX)]

/-- **Sharpness.** At every activity above the threshold some finite full system has a row that is
occupied with probability strictly below the infinite-ring value. -/
theorem exists_violation {t : ℝ} (ht : 0 < t) (h : ¬ Below t) :
    ∃ (R : Type) (_ : Fintype R) (G : SimpleGraph (V R)) (m : V R → ℝ) (i : R),
      IsSystem G m ∧ occupancy G m t i < 1 - 1/√(1+4*t) := by
  obtain ⟨hp, h1, -, -⟩ := par_spec ht
  rw [below_iff ht, not_le] at h
  obtain ⟨X, q, hq, hX, hG⟩ := exists_large hp h
  rw [h1] at hG
  obtain ⟨R, i, G, m, r, hs, -, hlt⟩ := violation_of_gad ht hq le_rfl hX hG
  exact ⟨R, i, G, m, r, hs, hlt⟩

/-- **Exact threshold.** The infinite-ring value bounds the occupancy of every row of every finite
full system if and only if the scalar condition holds. -/
theorem occupancy_iff {t : ℝ} (ht : 0 < t) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → ∀ i, 1 - 1/√(1+4*t) ≤ occupancy G m t i) ↔
    Below t := by
  refine ⟨fun h => ?_, fun h R L _ _ G m hG i => (occupancy_gt hG ht h i).le⟩
  by_contra hB
  obtain ⟨R, _, G, m, i, hG, hlt⟩ := exists_violation ht hB
  exact (h R (fun _ => Fin 3) G m hG i).not_gt hlt

/-- The same with the threshold as a number. -/
theorem occupancy_threshold : ∃ τ : ℝ, 3 ≤ τ ∧ ∀ t, 0 < t →
    ((∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → ∀ i, 1 - 1/√(1+4*t) ≤ occupancy G m t i) ↔ t ≤ τ) := by
  obtain ⟨τ, -, h⟩ := exists_threshold
  exact ⟨τ, (h 3 (by norm_num)).mp below_three, fun t ht => (occupancy_iff ht).trans (h t ht)⟩

end Neutral
