module

public import FewHeavy.Start
public import FewHeavy.Stages
public import ShortRows.Main

/-!
# The count with few heavy labels

The first marks have rate `sampleRate n`. They contain an independent transversal with few heavy
labels. The stages replace nearly all its other labels. The labels that remain are at most `b`, and
each costs a factor of order `sampleRate n` in the number of independent transversals.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

/-- The rate of the first marks. -/
noncomputable def sampleRate (n : ℕ) : ℝ := 15552 * n ^ 2 * (1 + Real.log n)

theorem le_sampleRate {n : ℕ} (hn : 0 < n) : 15552 * n ≤ sampleRate n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  unfold sampleRate
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) this]

/-- The failure probability of the first marks. -/
theorem sample_fail {n : ℕ} (hn : 0 < n) :
    4 * (n * sampleRate n) ^ 2 * Real.exp (-(sampleRate n / (576 * n ^ 2))) ≤ 1 / 50 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog' : 1 + Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn0]
  have e1 : Real.exp (-(sampleRate n / (576 * n ^ 2))) = (Real.exp 1 ^ 27 * n ^ 27)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    rw [← Real.exp_natCast_mul, ← Real.exp_log (pow_pos hn0 27), Real.log_pow, ← Real.exp_add,
      sampleRate]
    congr 1
    field_simp
    push_cast
    ring
  have h1 : n * sampleRate n ≤ 15552 * n ^ 4 := by
    calc n * sampleRate n = 15552 * n ^ 3 * (1 + Real.log n) := by rw [sampleRate]; ring
      _ ≤ 15552 * n ^ 3 * n := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ n * sampleRate n := by rw [sampleRate]; positivity
  have h2 : (2.7 : ℝ) ^ 27 ≤ Real.exp 1 ^ 27 := by
    gcongr; linarith [Real.exp_one_gt_d9]
  have h3 : (n : ℝ) ^ 8 ≤ n ^ 27 := pow_le_pow_right₀ hn1 (by norm_num)
  rw [e1, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc 4 * (n * sampleRate n) ^ 2 ≤ 4 * (15552 * (n : ℝ) ^ 4) ^ 2 := by gcongr
    _ = 4 * 15552 ^ 2 * (n : ℝ) ^ 8 := by ring
    _ ≤ 1 / 50 * 2.7 ^ 27 * (n : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 1 / 50 * (Real.exp 1 ^ 27 * n ^ 27) := by
        rw [mul_assoc]; gcongr

variable {R V : Type*} [Fintype R] [Fintype V] [Nonempty R] {row : V → R} {adj : V → V → Prop}
  {r : ℕ}

/-- The first marks are regular with probability at least `0.98`. In short rows all labels are
marked. -/
theorem Joint.exists_start (hJ : Joint row adj r) {H : Finset V} {h : ℝ} (hh : 0 ≤ h)
    (hH : #H ≤ h * r) (hn : h ≤ Fintype.card R) :
    (49 / 50 : ℝ) ≤ ∑ P : Finset V, prob (min 1 (sampleRate (Fintype.card R) / r)) P *
      (if ∃ Y, Full row adj Y ∧ Y ⊆ P ∧ (#(Y ∩ H) : ℝ) ≤ 3 / 2 * h + 1 then 1 else 0) := by
  have hr := hJ.r_pos
  have hn0 : 0 < Fintype.card R := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast hn0
  have hk := le_sampleRate hn0
  rcases le_total (sampleRate (Fintype.card R)) r with hkr | hkr
  · rw [min_eq_right ((div_le_one hr).mpr hkr)]
    have hk0 : 0 < sampleRate (Fintype.card R) := by linarith
    refine le_trans (by norm_num) ((sum_prob_not ((hJ.sum_prob_not_regular hH hn
      (by linarith) hkr).trans (sample_fail hn0))).trans (sum_le_sum fun P _ ↦
      mul_le_mul_of_nonneg_left (indicator_mono fun hP ↦ ?_)
        (prob_nonneg (by positivity) ((div_le_one hr).mpr hkr) P)))
    exact hJ.exists_full_of_regular hh hk0 (not_not.mp hP)
  · rw [min_eq_left ((one_le_div hr).mpr hkr)]
    have h1 := sum_prob_subset_disjoint (1 : ℝ) (disjoint_empty_right (univ : Finset V))
    rw [one_pow, card_empty, pow_zero, one_mul] at h1
    refine le_trans (by norm_num) (h1.ge.trans (sum_le_sum fun P _ ↦
      mul_le_mul_of_nonneg_left (indicator_mono fun hP ↦ ?_)
        (prob_nonneg zero_le_one le_rfl P)))
    obtain rfl : P = univ := univ_subset_iff.mp hP.1
    exact hJ.exists_full_of_regular hh hr (hJ.regular_univ hH)

/-- The probabilities of the marks: the stages are `j < J`, the first marks have rate `K`. -/
noncomputable def lightChance (c K : ℝ) (r J j : ℕ) : ℝ :=
  if j < J then rate r (unionRate c 1 J j) else min 1 (K / r)

theorem lightChance_self {c K : ℝ} {r J : ℕ} : lightChance c K r J J = min 1 (K / r) :=
  ite_eq_right (lt_irrefl J)

/-- The rate of a stage does not depend on the number of rows. -/
theorem lightChance_of_lt {c K : ℝ} {r n J j : ℕ} (hj : j < J) :
    lightChance c K r J j = rate r (unionRate c n J j) := by
  simp [lightChance, unionRate, hj]

section

variable {c K : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {J : ℕ}

include hc hc1

theorem lightChance_nonneg (hK : 0 ≤ K) (j : ℕ) : 0 ≤ lightChance c K r J j := by
  unfold lightChance
  split_ifs
  · exact rate_nonneg r.cast_nonneg (zero_le_one.trans (one_le_unionRate hc hc1 one_pos j))
  · positivity

omit hc hc1 in
theorem lightChance_le_one (j : ℕ) : lightChance c K r J j ≤ 1 := by
  unfold lightChance
  split_ifs
  exacts [rate_le_one _ _, min_le_left _ _]

/-- The mean weight of a label. -/
theorem sum_weight_lightChance (hr : (0 : ℝ) < r) (hJ : J ≠ 0) (hKJ : K ≤ 6 ^ J) :
    ∑ i : Fin (J + 1), (1 / 6 : ℝ) ^ (min (i : ℕ) J + 1) * lightChance c K r J i ≤
      43 / 42 * ((7 + 2 * Real.log (1 / c)) / (c * r)) := by
  have hL : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
  have h1 := sum_weight_unionRate hc hc1 one_pos (J := J)
    (by rw [Nat.cast_one]; exact one_lt_pow₀ one_lt_two hJ)
  rw [Fin.sum_univ_castSucc] at h1 ⊢
  have h2 : (0 : ℝ) ≤ (1 / 6) ^ (min ((Fin.last J : Fin (J + 1)) : ℕ) J + 1) *
      unionRate c 1 J (Fin.last J : Fin (J + 1)) :=
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_unionRate hc hc1 one_pos _))
  have h3 : ∑ i : Fin J, (1 / 6 : ℝ) ^ (min ((i.castSucc : Fin (J + 1)) : ℕ) J + 1) *
      lightChance c K r J (i.castSucc : Fin (J + 1)) ≤ (7 + 2 * Real.log (1 / c)) / c / r := by
    calc _ ≤ ∑ i : Fin J, (1 / 6 : ℝ) ^ (min ((i.castSucc : Fin (J + 1)) : ℕ) J + 1) *
          (unionRate c 1 J (i.castSucc : Fin (J + 1)) / r) := by
          refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [lightChance, Fin.val_castSucc, i.2, ite_true]
          exact rate_le _ _
      _ = (∑ i : Fin J, (1 / 6 : ℝ) ^ (min ((i.castSucc : Fin (J + 1)) : ℕ) J + 1) *
          unionRate c 1 J (i.castSucc : Fin (J + 1))) / r := by
          rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ _ := by gcongr; linarith
  have h4 : (1 / 6 : ℝ) ^ (min ((Fin.last J : Fin (J + 1)) : ℕ) J + 1) *
      lightChance c K r J (Fin.last J : Fin (J + 1)) ≤ 1 / 6 / r := by
    rw [Fin.val_last, min_self, lightChance_self, pow_succ]
    calc _ ≤ (1 / 6 : ℝ) ^ J * (1 / 6) * (6 ^ J / r) := by
          gcongr; exact (min_le_right _ _).trans (by gcongr)
      _ = _ := by rw [one_div, inv_pow]; field_simp
  have h5 : 1 / 6 / (r : ℝ) ≤ 1 / 42 * ((7 + 2 * Real.log (1 / c)) / (c * r)) := by
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (r : ℝ) * c ≤ r * 1 := by gcongr
    nlinarith [mul_nonneg hr.le hL]
  rw [div_div] at h3
  linarith

end

/-- An independent transversal with at most `b` labels in `H`. -/
def FullWith (row : V → R) (adj : V → V → Prop) (H : Finset V) (b : ℕ) (Y : Finset V) : Prop :=
  Full row adj Y ∧ #(Y ∩ H) ≤ b

/-- **The first marks and all stages succeed** with probability at least `3 / 4`. -/
theorem Joint.succeed_light (hJ : Joint row adj r) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {H : Finset V} (degree : ∀ v ∉ H, (#{w | adj v w} : ℝ) ≤ (1 - c) * r) {h : ℝ} (hh : 0 ≤ h)
    (hH : #H ≤ h * r) (hn : h ≤ Fintype.card R) {b₀ b : ℕ} (hb₀ : 3 / 2 * h + 1 < b₀ + 1)
    (hb : b₀ + h / c ≤ b) (J : ℕ) :
    (3 / 4 : ℝ) ≤ mean (lightChance c (sampleRate (Fintype.card R)) r J)
      fun ω : Fin (J + 1) → Finset V ↦ if Descended row adj ∅ (b : ℝ) ∅ J ω then 1 else 0 := by
  set n := Fintype.card R with hndef
  have hn0 : 0 < n := Fintype.card_pos
  have hr := hJ.r_pos
  have hK0 : 0 ≤ sampleRate n := le_trans (by positivity) (le_sampleRate hn0)
  set p := lightChance c (sampleRate n) r J with hp
  have p0 : ∀ j, 0 ≤ p j := lightChance_nonneg hc hc1 hK0
  have p1 : ∀ j, p j ≤ 1 := lightChance_le_one
  let Q := FullWith row adj H b₀
  have hstep : ∀ j < J, ∀ Y₀, Q Y₀ → 1 - (3 / 8 : ℝ) ^ (j + 2) ≤ ∑ P : Finset V, prob (p j) P *
      (if ∃ Y, Q Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧
        (#(Y.filter (· ∉ P)) : ℝ) ≤ (b : ℝ) + (n : ℝ) / 2 ^ (j + 1) then 1 else 0) := by
    intro j hj Y₀ ⟨hY, hY₀⟩
    set S := (Y₀ ∩ H).image row with hS
    have hold : #(Y₀.filter (row · ∈ S)) ≤ #S :=
      card_le_card_of_injOn row (fun t ht ↦ (mem_filter.mp ht).2)
        fun s hs t ht e ↦ (hY.1 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
    have hpj : p j = rate r (unionRate c n J j) := lightChance_of_lt hj
    have hfail := (sum_prob_certified_le (adj := adj) (row := row) hr hJ.card_le (Hᶜ ∪ Y₀) hold
      (one_le_unionRate hc hc1 hn0 j) (2 * n) (w := (n : ℝ) / 2 ^ (j + 1) * (c * r))).trans
      (union_stage_fail hc hc1 hn0 hJ.hr (card_le_univ S) hj)
    rw [← hpj] at hfail
    refine (sum_prob_not hfail).trans (sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
      (indicator_mono fun hP ↦ ?_) (prob_nonneg (p0 j) (p1 j) P))
    obtain ⟨Y, hYf, hsub, hYH, hfew⟩ := hJ.stage_light hc hc1 degree hH hY hP
    have hYH' := (card_le_card hYH).trans hY₀
    refine ⟨Y, ⟨hYf, hYH'⟩, hsub, ?_⟩
    have h1 : Y.filter (· ∉ P) ⊆ (Y ∩ H) ∪ Y.filter fun v ↦ v ∉ H ∧ v ∉ P := fun v hv ↦ by
      obtain ⟨hvY, hvP⟩ := mem_filter.mp hv
      by_cases hvH : v ∈ H
      · exact mem_union_left _ (mem_inter.mpr ⟨hvY, hvH⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hvY, hvH, hvP⟩)
    have h2 : (#(Y.filter (· ∉ P)) : ℝ) ≤ b₀ + #(Y.filter fun v ↦ v ∉ H ∧ v ∉ P) := by
      exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right hYH' _))
    linarith
  have hdesc := descend_keeping p0 p1 (Q := Q) (fun _ hY ↦ hY.1) hstep J le_rfl
  have hstart := hJ.exists_start hh hH hn
  rw [← hndef, ← lightChance_self (c := c) (J := J)] at hstart
  refine le_trans (by norm_num) (mul_le_mean_succ p0 p1 (s := 31 / 40) (by norm_num) hstart
    fun P ⟨Y₀, hY₀, hsub, hfew⟩ ↦ ?_)
  have hYb : #(Y₀ ∩ H) ≤ b₀ := Nat.lt_add_one_iff.mp (by exact_mod_cast hfew.trans_lt hb₀)
  have h1 := hdesc Y₀ ⟨hY₀, hYb⟩
  have h2 := sum_stage_fail J
  exact le_trans (by linarith) (h1.trans (mean_mono p0 p1 fun ω ↦ indicator_mono fun hω ↦
    hω.snoc fun v hv ↦ .inl (hsub hv)))

/-- **The count**, with a natural number `b` for the labels that no stage replaces. -/
theorem Joint.count_light (hJ : Joint row adj r) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {H : Finset V}
    (degree : ∀ v ∉ H, (#{w | adj v w} : ℝ) ≤ (1 - c) * r) {h : ℝ} (hh : 0 ≤ h)
    (hH : #H ≤ h * r) (hn : h ≤ Fintype.card R) {b₀ b : ℕ} (hb₀ : 3 / 2 * h + 1 < b₀ + 1)
    (hb : b₀ + h / c ≤ b) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ Fintype.card R ≤
      (6 * sampleRate (Fintype.card R)) ^ b * #(univ.filter (Full row adj)) := by
  set n := Fintype.card R with hndef
  have hn0 : 0 < n := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hr := hJ.r_pos
  have hL : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
  set K := sampleRate n with hK
  have hK1 : 1 ≤ K := by linarith [le_sampleRate hn0]
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hK1 (by norm_num : (1 : ℝ) < 6)
  set J := m + 1 with hJdef
  set A := (7 + 2 * Real.log (1 / c)) / (c * r) with hA
  have hA0 : 0 < A := by positivity
  have key := count_of_success (lightChance_nonneg hc hc1 (zero_le_one.trans hK1))
    lightChance_le_one hndef.symm (a := 1 / 6) (by norm_num) (by norm_num)
    (hJ.succeed_light hc hc1 degree hh hH hn hb₀ hb J)
    (sum_weight_lightChance hc hc1 hr (Nat.succ_ne_zero m) hm'.le) le_rfl
  rw [card_empty, pow_zero, one_mul, Nat.sub_zero] at key
  set F := (#(univ.filter (Full row adj)) : ℝ) with hF
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have e1 : c * r / (50 * (7 + 2 * Real.log (1 / c))) = 1 / 50 / A := by
    rw [hA]; field_simp
  have e2 : (1 / 50 : ℝ) ^ n ≤ (42 / 43 * (1 / 6) ^ 2) ^ n * (3 / 4) := by
    calc (1 / 50 : ℝ) ^ n =
          (42 / 43 * (1 / 6) ^ 2) ^ n * (1 / 50 / (42 / 43 * (1 / 6) ^ 2)) ^ n := by
          rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact (pow_le_of_le_one (by norm_num) (by norm_num) hn0.ne').trans
                    (by norm_num)
  have e3 : (6 : ℝ) ^ (b * J) * (1 / 6) ^ (b * J) = 1 := by rw [← mul_pow]; norm_num
  have e4 : (6 : ℝ) ^ (b * J) ≤ (6 * K) ^ b := by
    rw [mul_comm b J, pow_mul]
    gcongr
    rw [hJdef, pow_succ']
    gcongr
  rw [e1, div_pow (1 / 50 : ℝ), div_le_iff₀ (by positivity)]
  calc (1 / 50 : ℝ) ^ n ≤ (42 / 43 * (1 / 6) ^ 2) ^ n * (3 / 4) := e2
    _ = 6 ^ (b * J) * (42 / 43) ^ n * ((1 / 6) ^ (b * J + 2 * n) * (3 / 4)) := by
        rw [mul_pow, ← pow_mul, pow_add]
        linear_combination (-(42 / 43 : ℝ) ^ n * (1 / 6) ^ (2 * n) * (3 / 4)) * e3
    _ ≤ 6 ^ (b * J) * (42 / 43) ^ n * ((43 / 42 * A) ^ n * F) := by gcongr
    _ = 6 ^ (b * J) * F * A ^ n * (42 / 43 * (43 / 42)) ^ n := by
        rw [mul_pow (43 / 42 : ℝ), mul_pow (42 / 43 : ℝ)]; ring
    _ = 6 ^ (b * J) * F * A ^ n := by norm_num
    _ ≤ (6 * K) ^ b * F * A ^ n := by gcongr

end ShortRows
