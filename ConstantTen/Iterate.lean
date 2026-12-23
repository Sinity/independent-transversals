module

public import ConstantTen.Schedule
public import ConstantTen.Layers

@[expose] public section

/-!
# All stages together

A label has a score in `[0, 1]`. A stage sets the scores of the marked labels to one and divides
the others by `11`.
-/

namespace ConstantTen

open Finset Function Transversals

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {P : Finset (ι × κ)} {X : ι → κ} {w : ι × κ → ℝ}

noncomputable section

def rescore (w : ι × κ → ℝ) (P : Finset (ι × κ)) (v : ι × κ) : ℝ := if v ∈ P then 1 else w v / 11

omit [Fintype ι] [Fintype κ] in
theorem rescore_mem (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (P : Finset (ι × κ)) (v : ι × κ) :
    0 ≤ rescore w P v ∧ rescore w P v ≤ 1 := by
  obtain ⟨h0, h1⟩ := hw v
  unfold rescore
  split_ifs <;> constructor <;> linarith

omit [Fintype κ] in
/-- The loss of score in a good stage. -/
theorem score_le (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) {b : ℝ} {Y : ι → κ}
    (hY : ∀ i ∈ unmarked P Y, Y i = X i) (hb : (#(unmarked P Y) : ℝ) ≤ b) :
    ∏ i, w (i, X i) ≤ 11 ^ b * ∏ i, rescore w P (i, Y i) := by
  have h1 : ∏ i ∈ unmarked P Y, w (i, X i) = 11 ^ #(unmarked P Y) * ∏ i, rescore w P (i, Y i) := by
    have h0 : ∏ i ∈ unmarked P Y, rescore w P (i, Y i) = ∏ i, rescore w P (i, Y i) :=
      prod_subset (subset_univ _) fun i _ hi ↦ ite_eq_left (by simpa using hi)
    rw [← h0, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [rescore, ite_eq_right (mem_unmarked.1 hi), hY i hi]
    ring
  calc
    _ ≤ ∏ i ∈ unmarked P Y, w (i, X i) :=
      prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ ↦ (hw _).1) fun _ _ _ ↦ (hw _).2
    _ = _ := h1
    _ ≤ _ := by
      have : 0 ≤ ∏ i, rescore w P (i, Y i) := prod_nonneg fun i _ ↦ (rescore_mem hw P _).1
      rw [← Real.rpow_natCast]
      gcongr
      norm_num

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem layer_mono {r : ℕ} {w' : ι × κ → ℝ} (hw : ∀ v, 0 ≤ w v) (h : ∀ v, w v ≤ w' v) :
    layer F r w ≤ layer F r w' :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ prod_le_prod₀ (fun _ _ ↦ hw _) fun _ _ ↦ h _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem layer_nonneg {r : ℕ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ layer F r w :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hw _

/-- The mean of a layer over the marks. -/
theorem mean_layer (r : ℕ) (p : ℝ) (a b : ι × κ → ℝ) :
    ∑ P, bern p P * layer F r (fun v ↦ if v ∈ P then a v else b v) =
      layer F r fun v ↦ p * a v + (1 - p) * b v := by
  unfold layer
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ ↦ ?_
  have inj : Set.InjOn (fun i ↦ (i, Y i)) (D : Set ι) := fun _ _ _ _ e ↦ (Prod.mk.inj e).1
  have := bern_prod p (D.image fun i ↦ (i, Y i)) a b
  rw [prod_image inj] at this
  rw [← this]
  exact sum_congr rfl fun P _ ↦ by rw [prod_image inj]

theorem Closed.iterate (h : Closed G d F) (hN : 500 ≤ Fintype.card ι) {r : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : ∀ X ∈ F, a ≤ agree F X r) (J : ℕ) (X : ι → κ) (hX : X ∈ F)
    (w : ι × κ → ℝ) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    survive J * (a * ∏ i, w (i, X i)) ≤ 11 ^ (loss J * Fintype.card ι) *
      layer F r fun v ↦ w v / 11 ^ J + gain J / d := by
  classical
  have hd := h.d_pos
  induction J generalizing X w with
  | zero =>
    have h1 := layer_ge (F := F) (X₀ := X) r hw
    have h2 := mul_le_mul_of_nonneg_right (ha X hX)
      (prod_nonneg (s := univ) fun i _ ↦ (hw (i, X i)).1)
    simp only [survive, loss, gain, range_zero, sum_empty, pow_zero, zero_mul, Real.rpow_zero,
      zero_div, div_one, add_zero, one_mul]
    norm_num
    linarith
  | succ J ih =>
    set N := Fintype.card ι
    have hk := rate_ge J
    obtain ⟨hp, hp1, hpk⟩ := markProb_bounds h.pos (by linarith : 0 ≤ rate J)
    set p := markProb d (rate J)
    let Φ (P : Finset (ι × κ)) := layer F r fun v ↦ rescore w P v / 11 ^ J + gain J / d
    have hg := gain_nonneg J
    have hΦ (P) : 0 ≤ Φ P := layer_nonneg fun v ↦ by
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
    have bad := (h.bad_le hX hk).trans (exp_exponent_le hN J)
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
    have avg : ∑ P, bern p P * Φ P ≤ layer F r fun v ↦ w v / 11 ^ (J + 1) + gain (J + 1) / d := by
      have e (P) : Φ P = layer F r fun v ↦ if v ∈ P then 1 / 11 ^ J + gain J / d
          else w v / 11 / 11 ^ J + gain J / d := by
        simp only [Φ, rescore]
        congr 1
        funext v
        split_ifs <;> rfl
      simp only [e]
      rw [mean_layer r p (fun _ ↦ 1 / 11 ^ J + gain J / d)]
      refine layer_mono (fun v ↦ ?_) fun v ↦ ?_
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

/-- The scores `1` at the start give a bound for the size of `F`. -/
theorem Closed.half_le (h : Closed G d F) (hN : 500 ≤ Fintype.card ι) {r : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : ∀ X ∈ F, a ≤ agree F X r) (hF : F.Nonempty) :
    a / 2 ≤ 11 ^ (Fintype.card ι / 8 : ℝ) *
      (#F * (Fintype.card ι).choose r * (193.3 / d) ^ r) := by
  have hd := h.d_pos
  obtain ⟨X, hX⟩ := hF
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 0.0025 / d)
    (by norm_num : (1 / 11 : ℝ) < 1)
  have h1 := h.iterate hN ha0 ha J X hX (fun _ ↦ 1) fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have h2 : a / 2 ≤ survive J * (a * ∏ _i : ι, (1 : ℝ)) := by
    have : (1 / 2 : ℝ) ≤ survive J := by
      have : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
      unfold survive
      linarith
    rw [prod_const_one, mul_one]
    nlinarith
  refine h2.trans (h1.trans ?_)
  have h3 : layer F r (fun _ ↦ 193.3 / (d : ℝ)) =
      #F * (Fintype.card ι).choose r * (193.3 / d) ^ r := by
    unfold layer
    rw [sum_const, nsmul_eq_mul, mul_assoc]
    congr 1
    rw [sum_congr rfl fun D hD ↦ by rw [prod_const, (mem_powersetCard.1 hD).2], sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul]
  rw [← h3]
  have h4 : loss J * Fintype.card ι ≤ Fintype.card ι / 8 := by
    have := mul_le_mul_of_nonneg_right (loss_le J) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  have h5 := gain_nonneg J
  have h6 : 1 / 11 ^ J + gain J / d ≤ 193.3 / (d : ℝ) := by
    rw [one_div_pow] at hJ
    have h7 : gain J / d ≤ 193.2975 / d := by gcongr; exact gain_le J
    have h8 : (193.3 : ℝ) / d = 0.0025 / d + 193.2975 / d := by rw [← add_div]; norm_num
    linarith
  gcongr
  · exact layer_nonneg fun _ ↦ by positivity
  · norm_num
  · exact layer_mono (fun _ ↦ by positivity) fun _ ↦ h6

end

end ConstantTen
