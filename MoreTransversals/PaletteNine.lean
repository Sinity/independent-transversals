module

public import MoreTransversals.Tilt
public import ConstantNine.Iterate

@[expose] public section

/-!
# The potential for small parameters

The random marks of `ConstantNine` lead from any member of a closed family to a member with large
scores. For every weight `Q` this bounds the least potential from above. The argument is that of
`ConstantNine.Iterate`, with the potential in place of the number of agreements.
-/

namespace Potential

open Finset Function Transversals
open ConstantTen hiding level rate exponent gain level_ge exponent_eq exponent_le late gain_le
  gain_nonneg exp_exponent_le uncovered Stage
open ConstantNine

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {Q : (ι → κ) → ℝ} {s : ℝ} {w w' : ι × κ → ℝ}

noncomputable section

/-- The weighted sum of the products of `1 + s * score`. -/
def scored (Q : (ι → κ) → ℝ) (s : ℝ) (w : ι × κ → ℝ) : ℝ :=
  ∑ τ, Q τ * ∏ i, (1 + s * w (i, τ i))

theorem scored_nonneg (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ scored Q s w :=
  sum_nonneg fun τ _ ↦ mul_nonneg (hQ τ) (prod_nonneg fun i _ ↦ by
    have := hw (i, τ i)
    positivity)

theorem scored_mono (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) (hw : ∀ v, 0 ≤ w v) (h : ∀ v, w v ≤ w' v) :
    scored Q s w ≤ scored Q s w' := by
  refine sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (hQ τ)
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have := hw (i, τ i)
    positivity
  · have := mul_le_mul_of_nonneg_left (h (i, τ i)) hs
    linarith

theorem scored_const (c : ℝ) :
    scored Q s (fun _ ↦ c) = (1 + s * c) ^ Fintype.card ι * ∑ τ, Q τ := by
  simp only [scored, prod_const, card_univ, ← sum_mul]
  ring

/-- The scores of `X` turn agreements with `X` into scores of the target. -/
theorem scored_ge (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (X : ι → κ) :
    pot Q s univ X * ∏ i, w (i, X i) ≤ scored Q s w := by
  rw [pot, sum_mul]
  refine sum_le_sum fun τ _ ↦ ?_
  rw [mul_assoc, agr, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_) (hQ τ)
  · have := (hw (i, X i)).1
    split_ifs <;> positivity
  · have h1 := hw (i, X i)
    have h2 := hw (i, τ i)
    split_ifs with e
    · rw [← e]
      linarith
    · have := mul_nonneg hs h2.1
      linarith

/-- The mean over the marks. -/
theorem mean_scored (p : ℝ) (a b : ι × κ → ℝ) :
    ∑ P, bern p P * scored Q s (fun v ↦ if v ∈ P then a v else b v) =
      scored Q s fun v ↦ p * a v + (1 - p) * b v := by
  unfold scored
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  have inj : Set.InjOn (fun i ↦ (i, τ i)) ((univ : Finset ι) : Set ι) :=
    fun _ _ _ _ e ↦ (Prod.mk.inj e).1
  have h1 := bern_prod p (univ.image fun i ↦ (i, τ i)) (fun v ↦ 1 + s * a v) fun v ↦ 1 + s * b v
  rw [prod_image inj] at h1
  have e1 : ∏ i, (1 + s * (p * a (i, τ i) + (1 - p) * b (i, τ i))) =
      ∏ i, (p * (1 + s * a (i, τ i)) + (1 - p) * (1 + s * b (i, τ i))) :=
    prod_congr rfl fun i _ ↦ by ring
  rw [e1, ← h1, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [prod_image inj]
  have e2 : ∏ i, (1 + s * if (i, τ i) ∈ P then a (i, τ i) else b (i, τ i)) =
      ∏ i, if (i, τ i) ∈ P then 1 + s * a (i, τ i) else 1 + s * b (i, τ i) :=
    prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [e2]
  ring

/-- The mean over the marks of all stages, seen from one member `X` of the family. -/
theorem scored_iterate (h : Closed G d F) (hN : 5000 ≤ Fintype.card ι) (hQ : ∀ τ, 0 ≤ Q τ) (hs' : 0 ≤ s)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ X ∈ F, a ≤ pot Q s univ X) (J : ℕ) (X : ι → κ) (hX : X ∈ F)
    (w : ι × κ → ℝ) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    survive J * (a * ∏ i, w (i, X i)) ≤ 11 ^ (loss J * Fintype.card ι) *
      scored Q s fun v ↦ w v / 11 ^ J + gain J / d := by
  classical
  have hd := h.d_pos
  induction J generalizing X w with
  | zero =>
    have h1 := scored_ge hQ hs' hw X
    have h2 := mul_le_mul_of_nonneg_right (ha X hX)
      (prod_nonneg (s := univ) fun i _ ↦ (hw (i, X i)).1)
    simp only [survive, loss, gain, range_zero, sum_empty, pow_zero, zero_mul, Real.rpow_zero,
      zero_div, div_one, add_zero, one_mul]
    norm_num
    linarith
  | succ J ih =>
    set N := Fintype.card ι
    have hk := rate_pos J
    obtain ⟨hp, hp1, hpk⟩ := markProb_bounds h.pos hk.le
    set p := markProb d (rate J)
    let Φ (P : Finset (ι × κ)) := scored Q s fun v ↦ rescore w P v / 11 ^ J + gain J / d
    have hg := gain_nonneg J
    have hΦ (P) : 0 ≤ Φ P := scored_nonneg hQ hs' fun v ↦ by
      have := (rescore_mem hw P v).1
      positivity
    have hs : 0 ≤ survive J := by unfold survive; positivity
    have hprod : 0 ≤ ∏ i, w (i, X i) := prod_nonneg fun i _ ↦ (hw _).1
    set c := survive J * (a * ∏ i, w (i, X i))
    have hc : 0 ≤ c := by positivity
    have good (P) (hP : Good F X (share J * N) P) : c ≤ 11 ^ (loss (J + 1) * N) * Φ P := by
      obtain ⟨Y, hY, hYX, hb⟩ := hP
      have h1 := score_le hw hYX hb
      have h2 := ih Y hY (rescore w P) (rescore_mem hw P)
      calc
        c ≤ survive J * (a * (11 ^ (share J * N) * ∏ i, rescore w P (i, Y i))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ha0) hs
        _ = 11 ^ (share J * N) * (survive J * (a * ∏ i, rescore w P (i, Y i))) := by ring
        _ ≤ 11 ^ (share J * N) * (11 ^ (loss J * N) * Φ P) := by gcongr
        _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), loss, loss, sum_range_succ]
          congr 2
          ring
    have bad := (bad_le h hX (share_pos J) (by linarith [share_le J]) (rate'_pos J) (gap_ge' J)
      (cost_nonneg J) (theta_nonneg J)).trans (exp_exponent_le hN J)
    have split := sum_filter_add_sum_filter_not univ (Good F X (share J * N)) (bern p)
    rw [bern_sum] at split
    have mean : (1 - (1 / 4) ^ (J + 1)) * c ≤ 11 ^ (loss (J + 1) * N) * ∑ P, bern p P * Φ P := by
      calc
        _ ≤ (∑ P with Good F X (share J * N) P, bern p P) * c := by
          gcongr
          linarith
        _ ≤ ∑ P with Good F X (share J * N) P, bern p P * (11 ^ (loss (J + 1) * N) * Φ P) := by
          rw [sum_mul]
          exact sum_le_sum fun P hP ↦
            mul_le_mul_of_nonneg_left (good P (mem_filter.1 hP).2) (bern_nonneg hp hp1 P)
        _ ≤ ∑ P, bern p P * (11 ^ (loss (J + 1) * N) * Φ P) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P _ _ ↦
            mul_nonneg (bern_nonneg hp hp1 P) (mul_nonneg (by positivity) (hΦ P))
        _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
    have avg : ∑ P, bern p P * Φ P ≤ scored Q s fun v ↦ w v / 11 ^ (J + 1) + gain (J + 1) / d := by
      have e (P) : Φ P = scored Q s fun v ↦ if v ∈ P then 1 / 11 ^ J + gain J / d
          else w v / 11 / 11 ^ J + gain J / d := by
        simp only [Φ, rescore]
        congr 1
        funext v
        split_ifs <;> rfl
      simp only [e]
      rw [mean_scored p (fun _ ↦ 1 / 11 ^ J + gain J / d)]
      refine scored_mono hQ hs' (fun v ↦ ?_) fun v ↦ ?_
      · have := (hw v).1
        have : 0 ≤ 1 - p := by linarith
        positivity
      · have h1 := (hw v).1
        have e1 : gain (J + 1) / d = gain J / d + rate J / 2 / 11 ^ J / d := by
          rw [gain, sum_range_succ, ← gain, add_div]
        have e2 : p * (1 / 11 ^ J) ≤ rate J / 2 / 11 ^ J / d := by
          have : p ≤ rate J / 2 / d := by
            rw [div_div, le_div_iff₀ (by positivity)]
            linarith
          calc
            _ ≤ rate J / 2 / d * (1 / 11 ^ J) := by gcongr
            _ = _ := by ring
        have e3 : (1 - p) * (w v / 11 / 11 ^ J) ≤ w v / 11 ^ (J + 1) := by
          have e4 : w v / 11 / 11 ^ J = w v / 11 ^ (J + 1) := by rw [pow_succ']; field_simp
          rw [e4]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        rw [e1]
        linarith
    calc
      _ ≤ (1 - (1 / 4) ^ (J + 1)) * survive J * (a * ∏ i, w (i, X i)) :=
        mul_le_mul_of_nonneg_right (survive_step J) (by positivity)
      _ = (1 - (1 / 4) ^ (J + 1)) * c := by ring
      _ ≤ _ := mean.trans (by gcongr)

/-- **The start.** Some member of the family has a small potential, for every `s`. -/
theorem start (h : Closed G d F) (hN : 5000 ≤ Fintype.card ι) (hF : F.Nonempty)
    (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) :
    ∃ Y ∈ F, pot Q s univ Y ≤ 2 * 11 ^ (Fintype.card ι / 8 : ℝ) *
      ((1 + s * (128.41 / d)) ^ Fintype.card ι * ∑ τ, Q τ) := by
  have hd := h.d_pos
  obtain ⟨X, hX, hmin⟩ := exists_min_image F (pot Q s univ) hF
  refine ⟨X, hX, ?_⟩
  set a := pot Q s univ X
  have ha0 : 0 ≤ a := pot_nonneg hQ hs
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 0.007 / d)
    (by norm_num : (1 / 11 : ℝ) < 1)
  have h1 := scored_iterate h hN hQ hs ha0 hmin J X hX (fun _ ↦ 1) fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have h2 : a / 2 ≤ survive J * (a * ∏ _i : ι, (1 : ℝ)) := by
    have : (1 / 2 : ℝ) ≤ survive J := by
      have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
      unfold survive
      linarith
    rw [prod_const_one, mul_one]
    nlinarith
  have h3 := scored_const (Q := Q) (s := s) (128.41 / (d : ℝ))
  have h4 : loss J * Fintype.card ι ≤ Fintype.card ι / 8 := by
    have := mul_le_mul_of_nonneg_right (loss_le J) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  have h5 := gain_nonneg J
  have h6 : 1 / 11 ^ J + gain J / d ≤ 128.41 / (d : ℝ) := by
    rw [one_div_pow] at hJ
    have h7 : gain J / d ≤ 128.403 / d := by gcongr; exact gain_le J
    have h8 : (128.41 : ℝ) / d = 0.007 / d + 128.403 / d := by rw [← add_div]; norm_num
    linarith
  have h7 : 11 ^ (loss J * Fintype.card ι) * scored Q s (fun _ ↦ 1 / 11 ^ J + gain J / d) ≤
      11 ^ (Fintype.card ι / 8 : ℝ) * scored Q s fun _ ↦ 128.41 / (d : ℝ) := by
    have h8 : 0 ≤ scored Q s (fun _ : ι × κ ↦ 1 / 11 ^ J + gain J / d) :=
      scored_nonneg hQ hs fun _ ↦ by positivity
    gcongr
    · norm_num
    · exact scored_mono hQ hs (fun _ ↦ by positivity) fun _ ↦ h6
  rw [h3] at h7
  linarith [h2.trans (h1.trans h7)]

end

end Potential
