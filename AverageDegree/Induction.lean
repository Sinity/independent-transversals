module

public import AverageDegree.Colouring
public import AverageDegree.Batch
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Induction on the number of batches

`Claim k x` says: if the rows have about `x * D` labels of average degree about `k * β * D`, then
the logarithm of the number of independent transversals per row is at least `log D` plus the mean
of `log (x - j * b) - h`, `j < k`, up to an arbitrarily small error. One batch reduces `k + 1` to
`k` and `x` to `x - b`. Since each claim comes with its own slack `η`, no error is tracked through
the batches.
-/

namespace AverageDegree
open Finset Real Filter Topology Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

/-- Exponentially small tails beat every power of `D`. -/
theorem exists_tail_le {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ) (p : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, exp (-ρ * D / D ^ (7 / 8 : ℝ)) * (C * D ^ p) ≤ e := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 * p : ℝ) ρ hρ).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num))
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp (h2.eventually (ge_mem_nhds he))
  refine ⟨max D₁ 1, fun D hD => ?_⟩
  have hD0 : 0 < D := by linarith [le_max_right D₁ 1]
  refine le_trans (le_of_eq ?_) (hD₁ D ((le_max_left _ _).trans hD))
  have e1 : D / D ^ (7 / 8 : ℝ) = D ^ (1 / 8 : ℝ) := by
    rw [div_eq_iff (by positivity), ← rpow_add hD0]; norm_num
  have e2 : (D ^ (1 / 8 : ℝ)) ^ (8 * p : ℝ) = D ^ p := by
    rw [← rpow_mul hD0.le, show (1 / 8 : ℝ) * (8 * p) = p by ring, rpow_natCast]
  simp only [Function.comp]
  rw [mul_div_assoc, e1, e2]; ring

theorem exists_small_exp {C e : ℝ} (he : 0 < e) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (exp h - 1) * C ≤ e := by
  have h1 : Tendsto (fun h : ℝ => (exp h - 1) * C) (𝓝 0) (𝓝 ((exp 0 - 1) * C)) :=
    ((continuous_exp.sub continuous_const).mul continuous_const).tendsto 0
  rw [exp_zero, sub_self, zero_mul] at h1
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (ge_mem_nhds he))
  refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, hr' ?_⟩
  rw [dist_zero_right, norm_of_nonneg (by positivity)]
  linarith [min_le_left (r / 2) 1]

/-- `j`-th batch: `x - j * b` labels per unit of `D`, and a loss `h` for avoiding conflicts. -/
def logSum (b h : ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range k, (log (x - j * b) - h)

theorem logSum_succ (b h : ℝ) (k : ℕ) (x : ℝ) :
    logSum b h (k + 1) x = (log x - h) + logSum b h k (x - b) := by
  rw [logSum, sum_range_succ', add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun j _ => ?_
    push_cast; ring_nf

theorem logSum_le {a b h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) {x : ℝ} (hx : a + k * b ≤ x) :
    logSum b h k x ≤ k * (log x - h) := by
  refine (sum_le_card_nsmul _ _ (log x - h) fun j hj => ?_).trans_eq (by simp)
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hj).le
  have h1 : (j : ℝ) * b ≤ k * b := mul_le_mul_of_nonneg_right hj' hb
  have h2 : (0 : ℝ) ≤ j * b := by positivity
  have := log_le_log (show 0 < x - j * b by linarith) (show x - j * b ≤ x by linarith)
  linarith

/-- The statement proved by induction on the number `k` of batches. -/
def Claim (β b h M : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ (ι : Type) [Fintype ι] (t : ℕ)
    (G : SimpleGraph (ι × Fin t)), RowFree G → (k = 0 → IsEmpty ι) →
    (x - η) * D ≤ t → (t : ℝ) ≤ D ^ 2 → (∀ v, (deg G v : ℝ) ≤ M * (k * β + η) * D) →
    (∀ v j, (ldeg G v j : ℝ) ≤ D ^ (7 / 8 : ℝ)) →
    (∀ i, ∑ y, (deg G (i, y) : ℝ) ≤ (k * β + η) * D * t) →
    (D * exp (logSum b h k x / k - ε)) ^ Fintype.card ι ≤ count G

private theorem weigh {n m k : ℕ} (hm : m ≤ n) (hk : n ≤ (k + 1) * m) {u S ε X Y D : ℝ}
    (hD : 0 < D) (hS : S ≤ k * u) (hX : D * exp (u - ε) ≤ X) (hY : D * exp (S / k - ε) ≤ Y) :
    (D * exp ((u + S) / (k + 1 : ℕ) - ε)) ^ n ≤ X ^ m * Y ^ (n - m) := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have h1 : (D * exp (u - ε)) ^ m * (D * exp (S / k - ε)) ^ (n - m) ≤ X ^ m * Y ^ (n - m) := by
    gcongr
  refine le_trans ?_ h1
  rw [mul_pow, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hm,
    ← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [Nat.cast_sub hm]
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hk' : (n : ℝ) ≤ (k + 1) * m := by exact_mod_cast hk
  have hkk : (0 : ℝ) < k + 1 := by positivity
  suffices h : (n : ℝ) * ((u + S) / (k + 1 : ℕ)) ≤ m * u + (n - m) * (S / k) by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : m = n := by omega
    subst this
    simp at hS ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hv : S / k ≤ u := by rw [div_le_iff₀ hk0']; linarith
    have e1 : S = k * (S / k) := by field_simp
    set v := S / k
    rw [e1]
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ hkk]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hv)]

/-- One batch. -/
theorem claim_succ {a β b h M : ℝ} (ha : 0 < a) (hβ : 0 < β) (hM : 1 ≤ M) (h0 : 0 < h) (h1 : h ≤ 1)
    (hb : β * exp h < b) (hbudget : 256 * M * β / a ≤ h) {k : ℕ} {x : ℝ}
    (hx : a + (k + 1 : ℕ) * b ≤ x) (ih : Claim β b h M k (x - b)) :
    Claim β b h M (k + 1) x := by
  intro ε hε
  obtain ⟨η', hη', D₁, hD₁⟩ := ih (ε / 2) (by positivity)
  have hb0 : 0 < b := lt_trans (by positivity) hb
  have hkk : (1 : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkb : b ≤ (k + 1 : ℕ) * b := le_mul_of_one_le_left hb0.le hkk
  have hx0 : 0 < x := by linarith
  have hexph : 1 ≤ exp h := one_le_exp h0.le
  set R : ℝ := (k + 1 : ℕ) * β + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ (k + 1 : ℕ) * β := by positivity
                         linarith
  -- the slack
  obtain ⟨η, hη, hη1, hηβ, hηa, hηη, hηR, hηx, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ β / 2 ∧
      η ≤ a / 8 ∧ η ≤ η' / 8 ∧ η ≤ a * η' / (32 * R) ∧ η ≤ x * (1 - exp (-(ε / 2))) ∧
      η ≤ (b - β * exp h) / (2 * exp h) := by
    have p1 : 0 < x * (1 - exp (-(ε / 2))) :=
      mul_pos hx0 (sub_pos.mpr ((exp_lt_exp.mpr (by linarith)).trans_eq exp_zero))
    have p2 : 0 < (b - β * exp h) / (2 * exp h) := div_pos (sub_pos.mpr hb) (by positivity)
    refine ⟨min 1 (min (β / 2) (min (a / 8) (min (η' / 8) (min (a * η' / (32 * R))
      (min (x * (1 - exp (-(ε / 2)))) ((b - β * exp h) / (2 * exp h))))))), by positivity, ?_⟩
    simp only [le_refl, min_le_iff, true_or, or_true, and_self]
  set M₁ : ℝ := M * R with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  obtain ⟨g, hg0, hg1, hg⟩ := exists_small_exp (C := M₁) (half_pos hη)
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_load_tilt (C := 3 * M₁) (b := η / 2)
    (by positivity) (by positivity)
  obtain ⟨z₂, hz₂, hz₂'⟩ := exists_load_tilt (C := b) (b := η) hb0.le hη
  obtain ⟨A₁, hA₁⟩ := exists_tail_le (ρ := η / 2 * z₁ / 2) (by positivity) 1 0
    (e := 1 / 2) (by norm_num)
  obtain ⟨A₂, hA₂⟩ := exists_tail_le (ρ := η / 2 * z₁ / 2) (by positivity)
    (2 * (k + 1 : ℕ) * M₁) 3 (e := g / 2) (by positivity)
  obtain ⟨A₃, hA₃⟩ := exists_tail_le (ρ := η * z₂ / 2) (by positivity) 1 0
    (e := 1 / 2) (by norm_num)
  obtain ⟨A₄, hA₄⟩ := exists_tail_le (ρ := η * z₂ / 2) (by positivity)
    (M₁ * (M₁ + 2)) 4 (e := h / 4) (by positivity)
  refine ⟨η, hη, max D₁ (max A₁ (max A₂ (max A₃ (max A₄ (max 1 (max (8 / a) (max (4 / η')
    (32 * R / (a * η'))))))))), ?_⟩
  intro D hD ι _ t G hrow _ ht htD hdeg hldeg hsumdeg
  simp only [ge_iff_le, max_le_iff] at hD
  obtain ⟨hD₁', hDA₁, hDA₂, hDA₃, hDA₄, hD1, hDa, hDη, hDR⟩ := hD
  have hD0 : 0 < D := by linarith
  have hL : 0 < D ^ (7 / 8 : ℝ) := by positivity
  have hkR : (k + 1 : ℕ) * β + η ≤ R := by linarith
  -- maximum degree
  set Δ := ⌊M * ((k + 1 : ℕ) * β + η) * D⌋₊
  have hΔ (v) : deg G v ≤ Δ := Nat.le_floor (hdeg v)
  have hΔ' : (Δ : ℝ) ≤ M * ((k + 1 : ℕ) * β + η) * D := Nat.floor_le (by positivity)
  have hΔ₁ : (Δ : ℝ) ≤ M₁ * D := hΔ'.trans (by rw [hM₁]; gcongr)
  have haD : (a / 2 + b) * D ≤ t := le_trans (by gcongr; linarith) ht
  have ht4 : a / 2 * D ≤ t := le_trans (by gcongr; linarith) haD
  -- the colouring
  obtain ⟨c, hc⟩ := exists_colouring (k := k + 1) (Nat.succ_pos k) hΔ (M := M₁) (D := D)
    (η := η) (h := g) (z := z₁) (q := exp (-(η / 2 * z₁ / 2) * D / D ^ (7 / 8 : ℝ)))
    hL hldeg hD0.le hΔ₁ hM₁0 hη.le hg0.le hg1 hg hz₁.le hz₁' le_rfl
    (by have := hA₁ D hDA₁; simp only [pow_zero, mul_one] at this; linarith)
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (hA₂ D hDA₂)
      calc 2 * ((k + 1 : ℕ) : ℝ) * (t * Δ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * (D ^ 2 * (M₁ * D)) := by gcongr
        _ = _ := by ring)
  -- the largest class
  obtain ⟨col, -, hcol⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin (k + 1)))) univ_nonempty
    (f := fun _ => (Fintype.card ι : ℝ) / (k + 1 : ℕ)) (g := fun q => (#{i | c i = q} : ℝ)) (by
      have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := univ) (f := c)
        (fun _ _ => mem_univ _)
      rw [← Nat.cast_sum, ← h1, sum_const, card_univ, card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq; field_simp)
  set B : Finset ι := {i | c i = col}
  have hBn : #B ≤ Fintype.card ι := card_le_univ B
  have hnB : Fintype.card ι ≤ (k + 1) * #B := by
    rw [div_le_iff₀ (by positivity)] at hcol
    have : (Fintype.card ι : ℝ) ≤ ((k + 1) * #B : ℕ) := by push_cast at hcol ⊢; linarith
    exact_mod_cast this
  -- the remaining rows
  have hηD : 0 ≤ η * D := by positivity
  have hbD : 0 ≤ b * D := by positivity
  have hηaD : η * D ≤ a / 8 * D := by gcongr
  have hηηD : η * D ≤ η' / 8 * D := by gcongr
  have hH0 : 0 ≤ (t : ℝ) - b * D - η * D := by linarith
  set t' := ⌊(t : ℝ) - b * D - η * D⌋₊
  have ht' : (t' : ℝ) ≤ t - b * D - η * D := Nat.floor_le hH0
  have ht'' : (t : ℝ) - b * D - η * D - 1 < t' := Nat.sub_one_lt_floor _
  have hη'D : 1 ≤ η' / 4 * D := by
    rw [div_le_iff₀ hη'] at hDη; linarith
  have haD' : 1 ≤ a / 8 * D := by rw [div_le_iff₀ ha] at hDa; linarith
  have ht'a : a / 8 * D ≤ t' := by linarith
  have hkk0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hβη : ((k + 1 : ℕ) : ℝ) * β + η ≤ (β + η) * (k + 1 : ℕ) := by
    linarith [mul_le_mul_of_nonneg_left hkk hη.le]
  have hfrac : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) * β + η) ≤ k * β + η := by
    have e1 : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) * β + η) =
        k * β + η - η / (k + 1 : ℕ) := by
      field_simp; push_cast; ring
    rw [e1]; linarith [show 0 ≤ η / ((k + 1 : ℕ) : ℝ) by positivity]
  have hfrac0 : (0 : ℝ) ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hkk (by positivity))
  have key := batch (t := t) (k := k + 1) (Q := (D * exp (logSum b h k (x - b) / k - ε / 2)) ^
      (Fintype.card ι - #B)) (t' := t') (h := h) (H := b * D) (C := b) (z := z₂) (η := η) (D := D)
      (A := ((k + 1 : ℕ) * β + η) * D) (E := 2 * M * β * D) (L := D ^ (7 / 8 : ℝ))
      (q := exp (-(η * z₂ / 2) * D / D ^ (7 / 8 : ℝ)))
      (by
        have : (3 : ℝ) ≤ t := by linarith
        exact_mod_cast this)
      hrow hΔ (Nat.succ_pos k) B (by positivity) hL hldeg hD0.le hη.le
      (fun v => (hc v col).1) (fun v => (hc v col).2)
      (fun v => (hc v col).1.trans (by
        have e1 : (deg G v : ℝ) / (k + 1 : ℕ) ≤ M * (β + η) * D := by
          rw [div_le_iff₀ hkk0]
          refine (hdeg v).trans ?_
          calc _ ≤ M * ((β + η) * (k + 1 : ℕ)) * D := by gcongr
            _ = _ := by ring
        have e2 : η * D ≤ M * η * D := by
          have := mul_le_mul_of_nonneg_right hM (mul_nonneg hη.le hD0.le); linarith
        have e3 : M * (2 * η) * D ≤ M * β * D := by gcongr; linarith
        linarith))
      (fun i => hsumdeg i) h0.le h1
      (by
        have e1 : ((k + 1 : ℕ) * β + η) * D / (k + 1 : ℕ) ≤ (β + η) * D := by
          rw [div_le_iff₀ hkk0]
          calc _ ≤ ((β + η) * (k + 1 : ℕ)) * D := by gcongr
            _ = _ := by ring
        rw [le_div_iff₀ (by positivity)] at hηb
        calc _ ≤ exp h * ((β + η) * D + η * D) := by gcongr
          _ = (β * exp h + η * (2 * exp h)) * D := by ring
          _ ≤ b * D := by gcongr; linarith)
      (by linarith) le_rfl hz₂.le hz₂' le_rfl
      (by have := hA₃ D hDA₃; simp only [pow_zero, mul_one] at this; linarith)
      (by
        have e1 : 16 * (2 * M * β * D) / t ≤ h / 4 := by
          have : 16 * (2 * M * β * D) / t ≤ 16 * (2 * M * β * D) / (a / 2 * D) := by gcongr
          refine this.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hbudget
            (show (0 : ℝ) ≤ 4 by norm_num)))
          field_simp; ring
        have e2 : exp (-(η * z₂ / 2) * D / D ^ (7 / 8 : ℝ)) * (t * Δ * (Δ + 2)) ≤ h / 4 := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (hA₄ D hDA₄)
          calc (t : ℝ) * Δ * (Δ + 2) ≤ D ^ 2 * (M₁ * D) * (M₁ * D + 2 * D) := by gcongr; linarith
            _ = _ := by ring
        linarith)
      ht' (by positivity) (by
        intro G' hrow' hdeg' hldeg' hsum'
        have hcard : Fintype.card {i // i ∉ B} = Fintype.card ι - #B := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [← hcard]
        refine hD₁ D hD₁' {i // i ∉ B} t' G' hrow' ?_ ?_ ?_ ?_ hldeg' ?_
        · rintro rfl
          exact ⟨fun i => i.2 (mem_filter.mpr ⟨mem_univ _, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
        · linarith
        · exact le_trans (by linarith) htD
        · intro v
          refine (hdeg' v).trans ?_
          have e1 := mul_le_mul_of_nonneg_left hΔ' hfrac0
          have e2 := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ M * D by positivity)
          have e3 : η * D ≤ M * η * D := by
            have := mul_le_mul_of_nonneg_right hM (mul_nonneg hη.le hD0.le); linarith
          have e4 : M * D * (k * β + η + η) ≤ M * D * (k * β + η') :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        · intro i
          refine (hsum' i).trans ?_
          have e1 : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((t - b * D) * (((k + 1 : ℕ) * β + η) * D)) ≤
              (k * β + η) * D * (t - b * D) := by
            have := mul_le_mul_of_nonneg_left hfrac
              (show 0 ≤ D * (t - b * D) from mul_nonneg hD0.le (by linarith))
            linarith
          have e2 : (k * β + η) * D * (t - b * D) ≤ (k * β + η) * D * (t' + η * D + 1) := by
            gcongr; linarith
          have e3 : (k * β + η) * (η * D + 1) ≤ η' / 2 * t' := by
            have f0 : k * β + η ≤ R := by push_cast at hkR; linarith
            have f1 : R * (η * D) ≤ a * η' / 32 * D := by
              rw [le_div_iff₀ (by positivity)] at hηR
              have := mul_le_mul_of_nonneg_right hηR hD0.le
              linarith
            have f2 : R * 1 ≤ a * η' / 32 * D := by
              rw [div_le_iff₀ (by positivity)] at hDR; linarith
            have f3 : (k * β + η) * (η * D + 1) ≤ R * (η * D + 1) := by gcongr
            have f4 := mul_le_mul_of_nonneg_left ht'a (show 0 ≤ η' / 2 by positivity)
            linarith
          have e4 := mul_le_mul_of_nonneg_left e3 hD0.le
          have e5 : 2 * η * D * t' ≤ η' / 2 * D * t' := by gcongr; linarith
          linarith)
  refine le_trans ?_ key
  rw [logSum_succ]
  refine weigh hBn hnB hD0 (logSum_le ha hb0.le k ?_ |>.trans ?_) ?_ (by gcongr; linarith)
  · push_cast at hx; linarith
  · have := log_le_log (show 0 < x - b by linarith) (show x - b ≤ x by linarith)
    gcongr
  · refine le_trans (b := D * exp (log x - h - ε / 2)) (by gcongr; linarith) ?_
    have e1 : x * exp (-(ε / 2)) * D ≤ t := le_trans (by gcongr; linarith) ht
    calc D * exp (log x - h - ε / 2) = x * exp (-(ε / 2)) * D * exp (-h) := by
          rw [show log x - h - ε / 2 = log x + -(ε / 2) + -h by ring, exp_add, exp_add,
            exp_log hx0]; ring
      _ ≤ _ := by gcongr

theorem claim {a β b h M : ℝ} (ha : 0 < a) (hβ : 0 < β) (hM : 1 ≤ M) (h0 : 0 < h) (h1 : h ≤ 1)
    (hb : β * exp h < b) (hbudget : 256 * M * β / a ≤ h) (k : ℕ) :
    ∀ x : ℝ, a + k * b ≤ x → Claim β b h M k x := by
  induction k with
  | zero =>
    intro x _ ε _
    refine ⟨1, one_pos, 0, fun D _ ι _ t G _ hι _ _ _ _ _ => ?_⟩
    have := hι rfl
    have : count G = 1 := by simp [count]
    simp [this]
  | succ k ih =>
    intro x hx
    refine claim_succ ha hβ hM h0 h1 hb hbudget hx (ih _ ?_)
    push_cast at hx; linarith

end
end AverageDegree
