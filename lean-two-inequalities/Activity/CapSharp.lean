import Activity.Cap
import Activity.Sharp

/-!
# Exact thresholds for every cap

The tree at cap `q` uses `q` child rows per root label. All other labels meet at most one row.
-/

open Finset Filter Topology
open scoped Classical
namespace Neutral

theorem ratio_eq_child {p : ℝ} (hp : 0 < p) {q : ℕ} (hq : 1 ≤ q) :
    1 + (1/(q:ℝ)) / (1/(p*(1+p)) + (2-1/(q:ℝ))/(1+p)) = NTUpper.ratio q p := by
  have hq0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 := one_sub_pos hp hq
  have h1' : 1 - p/(1+2*p)/q ≠ 0 := h1.ne'
  have h2 : 0 < 2*(q:ℝ) - 1 := by linarith
  have h3 : 0 < 1/(p*(1+p)) + (2-1/(q:ℝ))/(1+p) := by
    have : (2-1/(q:ℝ)) = (2*q-1)/q := by field_simp
    rw [this]; positivity
  have h4 : 0 < (q:ℝ)*(1+2*p) - p := by nlinarith
  have e1 : 1/(p*(1+p)) + (2-1/(q:ℝ))/(1+p) = (q*(1+2*p) - p)/(q*p*(1+p)) := by
    field_simp; ring
  have e2 : 1 - p/(1+2*p)/q = (q*(1+2*p) - p)/(q*(1+2*p)) := by field_simp
  unfold NTUpper.ratio
  rw [e1, e2]
  field_simp
  ring

/-- Above the scalar threshold for the cap `q` a gadget respecting this cap is too large. -/
theorem exists_large_cap {p : ℝ} (hp : 0 < p) {q : ℕ} (hq : 1 ≤ q) (h : ¬ CapCondition q p) :
    ∃ X, 1+p < X ∧ Gad q q (1/(p*(1+p))) 1 X := by
  set z := 1/(p*(1+p)) with hz
  have hz0 : 0 < z := by positivity
  have hv : 0 < 1+p := by linarith
  have hq1 : 1/(q:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hq
  have hq2 : 0 < 1/(q:ℝ) := by positivity
  have hden : 0 < z + (2-1/(q:ℝ))/(1+p) := by
    have : 0 < 2 - 1/(q:ℝ) := by linarith
    positivity
  have hit : Tendsto (fun n => (1 + (1/(q:ℝ)) / (z + (2-1/(q:ℝ))/iter z n))^q) atTop
      (𝓝 (NTUpper.ratio q p ^ q)) := by
    rw [← ratio_eq_child hp hq]
    exact ((tendsto_const_nhds.div ((tendsto_const_nhds.div (iter_tendsto hp) hv.ne').const_add _)
      hden.ne').const_add _).pow q
  obtain ⟨n, hn⟩ := (hit.eventually (lt_mem_nhds (not_le.mp h))).exists
  refine ⟨_, hn, ?_⟩
  have := ((gad_iter hz0 hq n).cone hz0 (iter_pos hz0 n) hq hq hq2.le hq1).pow q
  rwa [mul_one_div_cancel (by positivity), mul_one] at this

/-- **Exact threshold for each cap.** -/
theorem occupancy_cap_iff {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → Capped q G m →
        ∀ i, 1 - 1/√(1+4*t) ≤ occupancy G m t i) ↔ CapCondition q (par t) := by
  refine ⟨fun h => ?_, fun h R L _ _ G m hG hcap i => occupancy_ge_cap hG hq hcap ht h i⟩
  by_contra hB
  obtain ⟨hp, h1, -, -⟩ := par_spec ht
  obtain ⟨X, hX, hG⟩ := exists_large_cap hp hq hB
  rw [h1] at hG
  obtain ⟨R, _, G, m, i, hG, hcap, hlt⟩ := violation_of_gad ht hq le_rfl hX hG
  exact (h R (fun _ => Fin 3) G m hG hcap i).not_gt hlt

/-- At cap two the threshold is `2 + √5`. -/
theorem occupancy_cap_two {t : ℝ} (ht : 0 < t) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → Capped 2 G m →
        ∀ i, 1 - 1/√(1+4*t) ≤ occupancy G m t i) ↔ t ≤ 2+√5 := by
  rw [occupancy_cap_iff (by norm_num) ht]
  obtain ⟨hp, h1, -, -⟩ := par_spec ht
  obtain ⟨s, hs, h⟩ := NTUpper.finite_threshold (q := 2) le_rfl
  obtain ⟨c1, c2⟩ := NTUpper.cap_two
  have hg : 0 < (1+√5)/2 := by positivity
  have e : (1+√5)/2 = s := (h _ hg).1.mp (by exact_mod_cast c1)
  rw [CapCondition, (h _ hp).2, ← e, ← c2]
  generalize par t = p at hp h1
  rw [← h1]
  constructor
  · intro hle; nlinarith
  · intro hle; by_contra hn; push Not at hn; nlinarith

/-- With at most one row met by each label the bound holds at every activity. -/
theorem occupancy_cap_one {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (hG : IsSystem G m) (hcap : Capped 1 G m)
    {t : ℝ} (ht : 0 < t) (i : R) : 1 - 1/√(1+4*t) ≤ occupancy G m t i :=
  occupancy_ge_cap hG le_rfl hcap ht (capCondition_one (par_spec ht).1.le) i

end Neutral
