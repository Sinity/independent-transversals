import Pointwise.Thin

/-!
# Halving (Proposition 2.8)

At the scale `M` the lists have `2 M` labels, the degrees are at most `b M` and the local degrees at
most `δ M`, all up to `8 M ^ (2/3)`. One random step leads from the scale `2 M` to the scale `M`. The
first step uses the tilted probabilities `(1 + γ h) / 2`.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

/-- cube root -/
def cr (M : ℝ) : ℝ := M ^ (1 / 3 : ℝ)

lemma cr_pow {M : ℝ} (hM : 0 ≤ M) : cr M ^ 3 = M := by
  unfold cr
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
lemma cr_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ cr M := Real.rpow_nonneg hM _
lemma cr_mono {M M' : ℝ} (hM : 0 ≤ M) (h : M ≤ M') : cr M ≤ cr M' :=
  Real.rpow_le_rpow hM h (by norm_num)
lemma cr_two {M : ℝ} (hM : 0 ≤ M) : 5 * cr (2 * M) ^ 2 ≤ 8 * cr M ^ 2 := by
  have h1 := cr_pow hM
  have h2 := cr_pow (mul_nonneg zero_le_two hM)
  have a0 := cr_nonneg hM
  have b0 := cr_nonneg (mul_nonneg zero_le_two hM)
  set a := cr M
  set b := cr (2 * M)
  refine le_of_pow_le_pow_left₀ (n := 3) three_ne_zero (by positivity) ?_
  have h3 : b ^ 3 = 2 * a ^ 3 := by rw [h1, h2]
  calc (5 * b ^ 2) ^ 3 = 125 * (b ^ 3) ^ 2 := by ring
    _ = 500 * (a ^ 3) ^ 2 := by rw [h3]; ring
    _ ≤ 512 * (a ^ 3) ^ 2 := by nlinarith [sq_nonneg (a ^ 3)]
    _ = _ := by ring

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- what is known at the scale `M` -/
structure HInv (G : SimpleGraph (ι × α)) (b δ M : ℝ) (Λ : ι → Finset α) : Prop where
  card : ∀ r, |(#(Λ r) : ℝ) - 2 * M| ≤ 8 * cr M ^ 2
  deg : ∀ u, deg G Λ u ≤ b * M + 8 * cr M ^ 2
  loc : ∀ u r, ldeg G Λ u r ≤ δ * M + 8 * cr M ^ 2

/-- from here on the exponential error is small enough -/
def Large (t₀ : ℝ) : Prop := ∀ t, t₀ ≤ t → 8 ≤ t ∧ 56 * t ^ 6 * Real.exp (-(t / 24)) ≤ 1

lemma exists_large : ∃ t₀, Large t₀ := by
  have h1 : Filter.Tendsto (fun t : ℝ => 56 * 24 ^ 6 * ((t / 24) ^ 6 * Real.exp (-(t / 24))))
      Filter.atTop (nhds (56 * 24 ^ 6 * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (Filter.tendsto_id.atTop_div_const (by norm_num))).const_mul _
  rw [mul_zero] at h1
  have h2 := (h1.eventually (gt_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop 8)
  obtain ⟨t₀, h⟩ := Filter.eventually_atTop.1 h2
  refine ⟨t₀, fun t ht => ⟨(h t ht).2, ?_⟩⟩
  have h3 := (h t ht).1
  calc _ = 56 * 24 ^ 6 * ((t / 24) ^ 6 * Real.exp (-(t / 24))) := by ring
    _ ≤ 1 := h3.le

variable {G : SimpleGraph (ι × α)}

/-- From the scale `2 M` to the scale `M`. -/
lemma halve_step {t₀ b δ M : ℝ} (ht : Large t₀) (b2 : b ≤ 2) (M0 : 0 < M)
    (hM : t₀ ≤ cr (2 * M)) {Λ : ι → Finset α} (H : HInv G b δ (2 * M) Λ) :
    ∃ ν : Law (ι → Finset α), (∀ Λ', ν.w Λ' ≠ 0 → HInv G b δ M Λ' ∧ ∀ r, Λ' r ⊆ Λ r) ∧
      (∀ (S : Finset ι) (z : ι → α), (∀ r ∈ S, z r ∈ Λ r) →
        ν.E (fun Λ' => ind (∀ r ∈ S, z r ∈ Λ' r)) ≤ ((1 + 1 / (2 * M)) * (1 / 2)) ^ #S) ∧
      ∀ r, ∀ a ∈ Λ r, 1 / 2 - 1 / (2 * M) ≤ ν.E (fun Λ' => ind (a ∈ Λ' r)) := by
  set t := cr (2 * M) with htd
  obtain ⟨t8, large⟩ := ht t hM
  have t3 : t ^ 3 = 2 * M := cr_pow (by linarith)
  have t2 : 8 * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have w : 5 * t ^ 2 ≤ 8 * cr M ^ 2 := cr_two M0.le
  have w0 : 0 ≤ t ^ 2 := sq_nonneg t
  obtain ⟨ν, h1, h2, h3⟩ := thin_step G Λ (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num) (by linarith : 5 ≤ t) large
    (fun r => by have := (abs_le.1 (H.card r)).2; rw [← htd, ← t3] at this; linarith)
    (fun u => by
      have := H.deg u; rw [← htd, ← t3] at this
      have h0 : b * t ^ 3 ≤ 2 * t ^ 3 := mul_le_mul_of_nonneg_right b2 (by linarith)
      linarith)
  refine ⟨ν, fun Λ' hΛ => ?_, fun S z hz => ?_, fun r a ha => ?_⟩
  · obtain ⟨g0, g1, g2, g3⟩ := h1 Λ' hΛ
    refine ⟨⟨fun r => ?_, fun u => ?_, fun u r => ?_⟩, g0⟩
    · have a1 := abs_le.1 (g1 r)
      have a2 := abs_le.1 (H.card r)
      rw [sum_const, nsmul_eq_mul] at a1
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · have a1 := g2 u
      rw [← sum_mul] at a1
      have a2 := H.deg u
      change ∑ v, ind (conf G Λ u v) ≤ _ at a2
      linarith
    · have a1 := g3 u r
      rw [← sum_mul] at a1
      have a2 := H.loc u r
      change ∑ b, ind (conf G Λ u (r, b)) ≤ _ at a2
      linarith
  · refine (h2 S z hz).trans_eq ?_
    rw [prod_const, t3, mul_pow]
  · have := h3 r a ha
    rwa [t3] at this

/-- `J` steps with probability `1/2`. -/
lemma halve {t₀ b δ M : ℝ} (ht : Large t₀) (b2 : b ≤ 2) (M2 : 2 ≤ M) (hM : t₀ ≤ cr M) (J : ℕ) :
    ∀ Λ : ι → Finset α, HInv G b δ (2 ^ J * M) Λ →
    ∃ ν : Law (ι → Finset α), (∀ Λ', ν.w Λ' ≠ 0 → HInv G b δ M Λ' ∧ ∀ r, Λ' r ⊆ Λ r) ∧
      (∀ (S : Finset ι) (z : ι → α), (∀ r ∈ S, z r ∈ Λ r) →
        ν.E (fun Λ' => ind (∀ r ∈ S, z r ∈ Λ' r))
          ≤ ((1 / 2) ^ J * Real.exp ((1 - (1 / 2) ^ J) / M)) ^ #S) ∧
      ∀ r, ∀ a ∈ Λ r, (1 / 2) ^ J * (1 - 2 / M * (1 - (1 / 2) ^ J))
        ≤ ν.E (fun Λ' => ind (a ∈ Λ' r)) := by
  have M0 : 0 < M := by linarith
  induction J with
  | zero =>
    intro Λ H
    rw [pow_zero, one_mul] at H
    refine ⟨Law.dirac Λ, fun Λ' h => ?_, fun S z hz => ?_, fun r a ha => ?_⟩
    · rw [Law.dirac_supp h]; exact ⟨H, fun r => Subset.rfl⟩
    · rw [Law.dirac_E, ind_true hz]; simp
    · rw [Law.dirac_E, ind_true ha]; simp
  | succ J ih =>
    intro Λ H
    set N := 2 ^ J * M with hN
    have P1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
    have N1 : M ≤ N := by rw [hN]; nlinarith
    have N0 : 0 < N := by linarith
    rw [show (2 : ℝ) ^ (J + 1) * M = 2 * N by rw [hN]; ring] at H
    obtain ⟨ν, h1, h2, h3⟩ := halve_step ht b2 N0 (hM.trans (cr_mono M0.le (by linarith))) H
    obtain ⟨Q, hQ⟩ := ν.exists_kernel fun Λ' h => ih Λ' (h1 Λ' h).1
    set y : ℝ := (1 / 2) ^ J with hy
    have y0 : 0 < y := by positivity
    have y1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hyN : 1 / (2 * N) = y / 2 / M := by
      rw [hN, hy, one_div_pow]; field_simp
    have hs : (1 / 2 : ℝ) ^ (J + 1) = y / 2 := by rw [pow_succ, ← hy]; ring
    refine ⟨ν.bind Q, fun Λ'' h => ?_, fun S z hz => ?_, fun r a ha => ?_⟩
    · obtain ⟨Λ', g1, g2⟩ := ν.bind_supp h
      obtain ⟨g3, g4⟩ := (hQ Λ' g1).1 Λ'' g2
      exact ⟨g3, fun r => (g4 r).trans ((h1 Λ' g1).2 r)⟩
    · rw [Law.bind_E]
      set U := y * Real.exp ((1 - y) / M) with hU
      have U0 : 0 ≤ U := by positivity
      have g1 : ν.E (fun Λ' => (Q Λ').E fun Λ'' => ind (∀ r ∈ S, z r ∈ Λ'' r))
          ≤ ν.E fun Λ' => U ^ #S * ind (∀ r ∈ S, z r ∈ Λ' r) := by
        refine ν.E_mono_supp fun Λ' g1 => ?_
        by_cases hz' : ∀ r ∈ S, z r ∈ Λ' r
        · rw [ind_true hz', mul_one]; exact (hQ Λ' g1).2.1 S z hz'
        · rw [ind_false hz', mul_zero]
          refine (Q Λ').E_le_of fun Λ'' g2 => (ind_false fun h => hz' fun r hr => ?_).le
          exact ((hQ Λ' g1).1 Λ'' g2).2 r (h r hr)
      rw [Law.E_smul] at g1
      refine g1.trans ((mul_le_mul_of_nonneg_left (h2 S z hz) (pow_nonneg U0 _)).trans ?_)
      rw [← mul_pow, hs]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have g2 : 1 + 1 / (2 * N) ≤ Real.exp (y / 2 / M) := by
        rw [hyN, add_comm]; exact Real.add_one_le_exp _
      calc U * ((1 + 1 / (2 * N)) * (1 / 2)) ≤ U * (Real.exp (y / 2 / M) * (1 / 2)) := by gcongr
        _ = y / 2 * (Real.exp ((1 - y) / M) * Real.exp (y / 2 / M)) := by rw [hU]; ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · rw [Law.bind_E]
      set l := y * (1 - 2 / M * (1 - y)) with hl
      have M1 : 2 / M ≤ 1 := by rw [div_le_one M0]; exact M2
      have M1' : 0 ≤ 2 / M := by positivity
      have l0 : 0 ≤ l := mul_nonneg y0.le (by nlinarith)
      have g1 : ν.E (fun Λ' => l * ind (a ∈ Λ' r))
          ≤ ν.E (fun Λ' => (Q Λ').E fun Λ'' => ind (a ∈ Λ'' r)) := by
        refine ν.E_mono_supp fun Λ' g1 => ?_
        by_cases ha' : a ∈ Λ' r
        · rw [ind_true ha', mul_one]; exact (hQ Λ' g1).2.2 r a ha'
        · rw [ind_false ha', mul_zero]; exact (Q Λ').E_nonneg fun _ => ind_nonneg _
      rw [Law.E_smul] at g1
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h3 r a ha) l0).trans g1)
      rw [hs, hyN, hl]
      have e : y / 2 / M = 2 / M * (y / 4) := by ring
      rw [e]
      have : 0 ≤ y * (2 / M * (1 - y)) * (2 / M * (y / 4)) := by
        have := sub_nonneg.2 y1
        positivity
      nlinarith

/-- **Proposition 2.8.** Random lists at the scale `M` with tilted probabilities. -/
theorem sublists {t₀ γ δ M : ℝ} (ht : Large t₀) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 4)
    (hM : t₀ ≤ cr M) (M2 : 2 ≤ M) {d J : ℕ} (hd : (d : ℝ) = 2 ^ (J + 1) * M)
    (hα : Fintype.card α = 2 * d) (hdeg : ∀ u, deg G (fun _ => univ) u ≤ d)
    (hloc : ∀ u r, ldeg G (fun _ => univ) u r ≤ δ * d) (h : ι × α → ℝ) (h2 : ∀ v, |h v| ≤ 2)
    (hsum : ∀ r, ∑ a, h (r, a) = 0) :
    ∃ ν : Law (ι → Finset α), (∀ Λ', ν.w Λ' ≠ 0 → HInv G (1 + 2 * γ) (2 * δ) M Λ') ∧
      (∀ (S : Finset ι) (z : ι → α), ν.E (fun Λ' => ind (∀ r ∈ S, z r ∈ Λ' r))
        ≤ ∏ r ∈ S, (Real.exp (2 / M) * (M / d) * (1 + γ * h (r, z r)))) ∧
      ∀ r a, (1 - 6 / M) * (M / d) * (1 + γ * h (r, a)) ≤ ν.E (fun Λ' => ind (a ∈ Λ' r)) := by
  have M0 : 0 < M := by linarith
  have P1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
  set N := 2 ^ J * M with hN
  have N1 : M ≤ N := by rw [hN]; nlinarith
  have N0 : 0 < N := by linarith
  have dN : (d : ℝ) = 2 * N := by rw [hd, hN]; ring
  have hγ : ∀ v, |γ * h v| ≤ 2 * γ := fun v => by
    rw [abs_mul, abs_of_nonneg γ0]; nlinarith [h2 v]
  have hb : ∀ v, 1 / 2 ≤ 1 + γ * h v ∧ 1 + γ * h v ≤ 1 + 2 * γ := fun v => by
    have := abs_le.1 (hγ v); constructor <;> linarith [this.1, this.2]
  set t := cr (2 * N) with htd
  obtain ⟨t8, large⟩ := ht t (hM.trans (cr_mono M0.le (by linarith)))
  have t3 : t ^ 3 = 2 * N := cr_pow (by linarith)
  have w : 5 * t ^ 2 ≤ 8 * cr N ^ 2 := cr_two N0.le
  have w0 : 0 ≤ t ^ 2 := sq_nonneg t
  have cα : (Fintype.card α : ℝ) = 4 * N := by rw [hα]; push_cast; rw [dN]; ring
  obtain ⟨ν, h3, h4, h5⟩ := thin_step G (fun _ => univ) (fun v => (1 + γ * h v) / 2)
    (fun v => by linarith [(hb v).1]) (fun v => by linarith [(hb v).2]) (by linarith : 5 ≤ t) large
    (fun r => by rw [t3, card_univ, cα]; linarith)
    (fun u => by rw [t3]; have := hdeg u; rw [dN] at this; linarith)
  have good : ∀ Λ', ν.w Λ' ≠ 0 → HInv G (1 + 2 * γ) (2 * δ) (2 ^ J * M) Λ' := fun Λ' hΛ => by
    obtain ⟨-, g1, g2, g3⟩ := h3 Λ' hΛ
    refine ⟨fun r => ?_, fun u => ?_, fun u r => ?_⟩
    · have a1 := g1 r
      rw [← sum_div, sum_add_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul, card_univ, cα] at a1
      rw [← hN]
      have a2 := abs_le.1 a1
      rw [abs_le]; constructor <;> linarith [a2.1, a2.2]
    · have a1 : ∑ v, ind (conf G (fun _ => univ) u v) * ((1 + γ * h v) / 2)
          ≤ deg G (fun _ => univ) u * ((1 + 2 * γ) / 2) := by
        unfold Pointwise.deg; rw [sum_mul]
        exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [(hb v).2]) (ind_nonneg _)
      have a2 := mul_le_mul_of_nonneg_right (hdeg u) (by linarith : 0 ≤ (1 + 2 * γ) / 2)
      rw [dN] at a2
      rw [← hN]
      linarith [g2 u]
    · have a1 : ∑ b, ind (conf G (fun _ => univ) u (r, b)) * ((1 + γ * h (r, b)) / 2)
          ≤ ldeg G (fun _ => univ) u r * 1 := by
        unfold Pointwise.ldeg; rw [sum_mul]
        exact sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (by linarith [(hb (r, b)).2]) (ind_nonneg _)
      have a2 := hloc u r
      rw [dN] at a2
      rw [← hN]
      linarith [g3 u r]
  obtain ⟨Q, hQ⟩ := ν.exists_kernel fun Λ' hΛ => halve ht (by linarith : 1 + 2 * γ ≤ 2) M2 hM J Λ'
    (good Λ' hΛ)
  set y : ℝ := (1 / 2) ^ J with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hyd : y / 2 = M / d := by
    rw [dN, hN, hy, one_div_pow]; field_simp
  have d0 : 0 < (d : ℝ) := by rw [dN]; linarith
  have dM : 1 / (d : ℝ) ≤ 1 / M := one_div_le_one_div_of_le M0 (by rw [dN]; linarith)
  have iM : 0 < 1 / M := by positivity
  refine ⟨ν.bind Q, fun Λ'' h => ?_, fun S z => ?_, fun r a => ?_⟩
  · obtain ⟨Λ', g1, g2⟩ := ν.bind_supp h
    exact ((hQ Λ' g1).1 Λ'' g2).1
  · rw [Law.bind_E]
    set U := y * Real.exp ((1 - y) / M) with hU
    have U0 : 0 ≤ U := by positivity
    have g1 : ν.E (fun Λ' => (Q Λ').E fun Λ'' => ind (∀ r ∈ S, z r ∈ Λ'' r))
        ≤ ν.E fun Λ' => U ^ #S * ind (∀ r ∈ S, z r ∈ Λ' r) := by
      refine ν.E_mono_supp fun Λ' g1 => ?_
      by_cases hz' : ∀ r ∈ S, z r ∈ Λ' r
      · rw [ind_true hz', mul_one]; exact (hQ Λ' g1).2.1 S z hz'
      · rw [ind_false hz', mul_zero]
        refine (Q Λ').E_le_of fun Λ'' g2 => (ind_false fun h => hz' fun r hr => ?_).le
        exact ((hQ Λ' g1).1 Λ'' g2).2 r (h r hr)
    rw [Law.E_smul] at g1
    refine g1.trans ((mul_le_mul_of_nonneg_left (h4 S z fun _ _ => mem_univ _)
      (pow_nonneg U0 _)).trans ?_)
    rw [← mul_assoc, ← mul_pow, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
    · have := (hb (r, z r)).1
      have : 0 ≤ (1 + γ * h (r, z r)) / 2 := by linarith
      positivity
    · have g2 : 1 + 1 / t ^ 3 ≤ Real.exp (1 / M) := by
        rw [t3, ← dN]
        exact (add_le_add_right dM 1).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      have g3 : Real.exp ((1 - y) / M) ≤ Real.exp (1 / M) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) M0.le)
      have g4 : 0 ≤ 1 + γ * h (r, z r) := by linarith [(hb (r, z r)).1]
      calc _ ≤ y * Real.exp (1 / M) * Real.exp (1 / M) * ((1 + γ * h (r, z r)) / 2) := by
            rw [hU]; gcongr
        _ = Real.exp (1 / M) * Real.exp (1 / M) * (y / 2) * (1 + γ * h (r, z r)) := by ring
        _ = _ := by rw [← Real.exp_add, hyd]; congr 3; ring
  · rw [Law.bind_E]
    set l := y * (1 - 2 / M * (1 - y)) with hl
    have M1 : 2 / M ≤ 1 := by rw [div_le_one M0]; exact M2
    have M1' : 0 ≤ 2 / M := by positivity
    have l0 : y * (1 - 2 / M) ≤ l := mul_le_mul_of_nonneg_left (by nlinarith) y0.le
    have g1 : ν.E (fun Λ' => y * (1 - 2 / M) * ind (a ∈ Λ' r))
        ≤ ν.E (fun Λ' => (Q Λ').E fun Λ'' => ind (a ∈ Λ'' r)) := by
      refine ν.E_mono_supp fun Λ' g1 => ?_
      by_cases ha' : a ∈ Λ' r
      · rw [ind_true ha', mul_one]; exact l0.trans ((hQ Λ' g1).2.2 r a ha')
      · rw [ind_false ha', mul_zero]; exact (Q Λ').E_nonneg fun _ => ind_nonneg _
    rw [Law.E_smul] at g1
    have g0 : 0 ≤ y * (1 - 2 / M) := mul_nonneg y0.le (by linarith)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h5 r a (mem_univ _)) g0).trans g1)
    rw [t3, ← dN, ← hyd]
    have k1 := (hb (r, a)).1
    set c := 1 + γ * h (r, a) with hc
    have k2 : c / 2 * (1 - 4 * (1 / M)) ≤ c / 2 - 1 / d := by nlinarith
    calc (1 - 6 / M) * (y / 2) * c = y * (c / 2 * (1 - 6 * (1 / M))) := by ring
      _ ≤ y * (c / 2 * ((1 - 2 / M) * (1 - 4 * (1 / M)))) := by
          have : (1 - 2 / M) * (1 - 4 * (1 / M)) = 1 - 6 * (1 / M) + 8 * (1 / M) ^ 2 := by ring
          rw [this]
          have : 0 ≤ y * (c / 2 * (8 * (1 / M) ^ 2)) := by positivity
          nlinarith
      _ = y * (1 - 2 / M) * (c / 2 * (1 - 4 * (1 / M))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 g0

end
end Pointwise
