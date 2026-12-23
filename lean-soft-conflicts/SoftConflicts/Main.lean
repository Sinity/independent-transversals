module

public import SoftConflicts.Lower

@[expose] public section

/-!
# The ring bound for conflicts with values in `[0, 1]`

`log_bound` is the lower bound for the logarithm of the mean weight, with a gain for missing
conflicts and for the defects of the pairs of rows. `exists_ring_of_le`: if the mean weight is at
most the value of the ring, the system is a ring.
-/

namespace SoftConflicts

open Finset Real
open scoped BigOperators Classical

variable {R V : Type*} [Fintype R] [LinearOrder R] [Fintype V] [Nonempty V]

omit [LinearOrder R] in
/-- The expected number of conflicts is at most `n / 4`. -/
theorem sum_dens_le (Q : Sys R V) : (∑ i, ∑ j, dens Q.c i j) / 2 ≤ Fintype.card R / 4 := by
  have h : ∀ i, ∑ j, dens Q.c i j ≤ 1 / 2 := by
    intro i
    simp only [dens]
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun a _ => Q.load_le i a
  have := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

/-- The value of the ring. -/
theorem ring_total_eq (u : ℝ) (n : ℕ) :
    big u ^ n + small u ^ n = big u ^ n * (1 + ratio u ^ n) := by
  have := (big_pos u).ne'
  rw [ratio, div_pow]
  field_simp

omit [LinearOrder R] [Nonempty V] in
theorem sum_defect_nonneg (Q : Sys R V) : 0 ≤ (∑ i, ∑ j, defect Q.c i j) / 2 :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => defect_nonneg Q i j) zero_le_two

/-- The bound with the constant `218.4`, and the system of links between halves behind it. -/
theorem log_bound_halves {d : ℕ} (hd : Fintype.card V = 2 * d) (hn : 3 ≤ Fintype.card R)
    (Q : Sys R V) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    ∃ H : Halves R V, distance Q.c H.c ≤ 42 * ((∑ i, ∑ j, defect Q.c i j) / 2) ∧
      log (big u ^ Fintype.card R + small u ^ Fintype.card R) +
          u * (Fintype.card R / 4 - (∑ i, ∑ j, dens Q.c i j) / 2) +
          u ^ 2 / 2 * (1 - 218.4 * u) * ((∑ i, ∑ j, defect Q.c i j) / 2) ≤
        log (mean Q.c u univ) := by
  obtain ⟨H, hH⟩ := exists_halves hd Q
  refine ⟨H, hH, ?_⟩
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hr := ratio_nonneg h0
  have hb := big_pos u
  have third_order := abs_rest_sub_le Q H.sys h0 h1
  change |_ - (log (mean H.c u univ) - second H.c u)| ≤ _ * distance Q.c H.c at third_order
  -- the bound for the links between halves
  have halves : log (1 + ratio u ^ Fintype.card R) + Fintype.card R * third u + second H.c u ≤
      log (mean H.c u univ) := by
    have h := lower_bound H.recursion H.link_symm H.irrefl H.card_link_le h0 h1 univ univ_nonempty
      fun _ _ s _ => mem_univ s
    rw [card_univ, max_eq_left hn] at h
    have hp : 0 < ∏ r : R, rowValue u (deg H.link r) := prod_pos fun _ _ => rowValue_pos _
    have hp1 : 0 < 1 + ratio u ^ Fintype.card R := by positivity
    have h2 := log_le_log (mul_pos hp1 hp) h
    rw [log_mul hp1.ne' hp.ne', log_prod fun r _ => (rowValue_pos _).ne'] at h2
    simp only [rowValue, log_exp, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
    rw [H.second_eq_sum, sum_add_distrib]
    linarith
  -- the second order
  have hvar : 0 ≤ ∑ i, var (load Q.c i) := sum_nonneg fun i _ => var_nonneg _
  have hmu := sum_dens_le Q
  have second_order := second_eq Q.symm u
  have hring : log (big u ^ Fintype.card R + small u ^ Fintype.card R) =
      Fintype.card R * log (big u) + log (1 + ratio u ^ Fintype.card R) := by
    rw [ring_total_eq, log_mul (by positivity) (by positivity), log_pow]
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have h3 := (abs_le.mp third_order).1
  have h4 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2.6 * u ^ 3)
  rw [hring]
  unfold third at halves
  generalize (∑ i, ∑ j, defect Q.c i j) / 2 = D at *
  generalize (∑ i, ∑ j, dens Q.c i j) / 2 = μ at *
  generalize ∑ i, var (load Q.c i) = W at *
  have h5 := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hmu)
  have h6 := mul_nonneg (sq_nonneg u) hvar
  linarith

/-- **The ring bound with its gain**, for conflicts with values in `[0, 1]`. -/
theorem log_bound {d : ℕ} (hd : Fintype.card V = 2 * d) (hn : 3 ≤ Fintype.card R)
    (Q : Sys R V) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    log (big u ^ Fintype.card R + small u ^ Fintype.card R) +
        u * (Fintype.card R / 4 - (∑ i, ∑ j, dens Q.c i j) / 2) +
        u ^ 2 / 2 * (1 - 220 * u) * ((∑ i, ∑ j, defect Q.c i j) / 2) ≤
      log (mean Q.c u univ) := by
  obtain ⟨H, -, h⟩ := log_bound_halves hd hn Q h0 h1
  refine le_trans ?_ h
  have := mul_nonneg (pow_nonneg h0 3) (sum_defect_nonneg Q)
  linarith

theorem ring_le_mean {d : ℕ} (hd : Fintype.card V = 2 * d) (hn : 3 ≤ Fintype.card R)
    (Q : Sys R V) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 220) :
    big u ^ Fintype.card R + small u ^ Fintype.card R ≤ mean Q.c u univ := by
  have h := log_bound hd hn Q h0 (by linarith)
  have hb := big_pos u
  have hs := small_nonneg h0
  have h2 := mul_nonneg h0 (sub_nonneg.mpr (sum_dens_le Q))
  have h3 : 0 ≤ u ^ 2 / 2 * (1 - 220 * u) * ((∑ i, ∑ j, defect Q.c i j) / 2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sum_defect_nonneg Q)
  exact (log_le_log_iff (by positivity) (Q.mean_pos h0 (by linarith) univ)).mp (by linarith)

omit [LinearOrder R] [Nonempty V] in
theorem eq_of_distance_nonpos {c c' : R → R → V → V → ℝ} (h : distance c c' ≤ 0) :
    c = c' := by
  have h0 : ∀ i j, 0 ≤ 𝔼 a, 𝔼 b, |c' i j a b - c i j a b| := fun i j =>
    expect_nonneg fun a _ => expect_nonneg fun b _ => abs_nonneg _
  have h1 : ∑ i, ∑ j, 𝔼 a, 𝔼 b, |c' i j a b - c i j a b| = 0 :=
    le_antisymm (by unfold distance at h; linarith)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => h0 i j)
  ext i j a b
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => h0 i j).mp h1 i
    (mem_univ i)
  have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).mp h2 j (mem_univ j)
  have h4 := (expect_eq_zero_iff_of_nonneg fun a _ =>
    expect_nonneg fun b _ => abs_nonneg _).mp h3 a (mem_univ a)
  have h5 := (expect_eq_zero_iff_of_nonneg fun b _ => abs_nonneg _).mp h4 b (mem_univ b)
  exact (sub_eq_zero.mp (abs_eq_zero.mp h5)).symm

/-- **Equality.** If the mean weight is at most the value of the ring, the conflicts are links
between halves that form one ring. -/
theorem exists_ring_of_le {d : ℕ} (hd : Fintype.card V = 2 * d) (hn : 3 ≤ Fintype.card R)
    (Q : Sys R V) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1 / 220)
    (h : mean Q.c u univ ≤ big u ^ Fintype.card R + small u ^ Fintype.card R) :
    ∃ H : Halves R V, Q.c = H.c ∧ ∃ g : ℕ → R,
      Piece H.link (RingNext (Fintype.card R)) (Fintype.card R) g := by
  have h1' : u ≤ 1 / 100 := by linarith
  obtain ⟨H, hH, hl⟩ := log_bound_halves hd hn Q h0.le h1'
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hb := big_pos u
  have hs := small_nonneg h0.le
  have h2 := log_le_log (Q.mean_pos h0.le (by linarith) univ) h
  have hmu := mul_nonneg h0.le (sub_nonneg.mpr (sum_dens_le Q))
  have hD := sum_defect_nonneg Q
  have hcoef : 0 < u ^ 2 / 2 * (1 - 218.4 * u) := mul_pos (by positivity) (by linarith)
  have hD0 : (∑ i, ∑ j, defect Q.c i j) / 2 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hcoef) hD
    linarith
  have hc : Q.c = H.c := eq_of_distance_nonpos (by linarith)
  refine ⟨H, hc, ?_⟩
  -- every row has two links
  have hdeg : ∀ r, deg H.link r = 2 := by
    have e : (Fintype.card R : ℝ) / 4 ≤ (∑ i, ∑ j, dens H.c i j) / 2 := by
      rw [← hc]
      refine le_of_mul_le_mul_left ?_ h0
      rw [hD0] at hl
      linarith
    have e2 : ∀ i, ∑ j, dens H.c i j = (deg H.link i : ℝ) / 4 := by
      intro i
      simp only [H.dens_eq]
      rw [← sum_filter, sum_const, nsmul_eq_mul, deg]
      ring
    simp only [e2, ← sum_div] at e
    have e3 : (∑ _i : R, 2 : ℕ) ≤ ∑ i, deg H.link i := by
      rw [sum_const, card_univ, smul_eq_mul]
      have : (Fintype.card R : ℝ) * 2 ≤ ∑ i, (deg H.link i : ℝ) := by linarith
      exact_mod_cast this
    have e4 := (sum_eq_sum_iff_of_le fun i _ => H.card_link_le i).mp
      (le_antisymm (sum_le_sum fun i _ => H.card_link_le i) e3)
    exact fun r => e4 r (mem_univ r)
  refine exists_ring H.recursion H.link_symm H.irrefl hdeg h0 h1' ?_
  rw [← ring_total_eq, ← hc]
  exact h

/-- The mean weight of a ring. -/
theorem mean_ring (H : Halves R V) {u : ℝ} (h1 : u ≤ 1 / 100) (hn : 3 ≤ Fintype.card R)
    {g : ℕ → R} (hg : Piece H.link (RingNext (Fintype.card R)) (Fintype.card R) g) :
    mean H.c u univ = big u ^ Fintype.card R + small u ^ Fintype.card R := by
  have hu : (range (Fintype.card R)).image g = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn fun i hi j hj e =>
      hg.inj i (by simpa using hi) j (by simpa using hj) e, card_range]
  have hf : Recursion H.link (u / 4) (mean H.c u) := H.recursion
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  rw [hm] at hg hu ⊢
  rw [hf.ring hg fun i _ => mem_univ _, hu, sdiff_self, ring_value h1, ← ring_total_eq]
  change _ * mean H.c u ∅ = _
  rw [mean_empty, mul_one]

end SoftConflicts
