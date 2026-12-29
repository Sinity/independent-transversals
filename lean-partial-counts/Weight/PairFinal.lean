import Weight.PairPre
import Weight.FinalCounts

/-! # The ring bound for hard conflicts up to 6300/1369

Pair the exact earlier fee with the existing gain and last loss. The
transfer gives strictly positive margins at the endpoint. The count
and graph conversions follow Weight.FinalCounts. -/

open Finset Neutral
open scoped Classical
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

/-- The missing input of final_46, with the budget rounded upwards. -/
theorem pair_input (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    LossOn G μ (1/2) (627973/1000000) (596/100000 * defect G μ) := by
  have hp := pair_loss hG hn
  have he := defect_nonneg (isSystem_partial hG)
  refine ⟨hp.ordered, by positivity, fun x hx hx' => ?_⟩
  exact (hp.bound x hx hx').trans (by linarith only [he])

/-- Using the unrounded budget gives the following stability estimate. -/
theorem final_63 (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 6300/1369) :
    ringZ (Fintype.card R) t * Real.exp
      (109703715541/1500000000000 * spareMass G μ +
        63303277319/252000000000000 * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) := by
  refine final_transfer hG hn (b := 63/100) (by norm_num) le_rfl (pair_loss hG hn)
    (ratio_sharp_gain_strong hG hn) ?_ ?_ (by norm_num) (by norm_num) ht (hu.trans (by norm_num [act]))
  · unfold defect
    intro he
    linarith only [he, spareMass_nonneg (isSystem_partial hG), splitMass_nonneg (isSystem_partial hG)]
  · rw [defect]
    ring

/-- The lower bound, including one and two rows and activity zero. -/
theorem total_pair_le [Nonempty R] (hG : IsSystem G μ) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 6300/1369) :
    ringZ (Fintype.card R) t ≤ Z G μ t := by
  rcases le_total t 2 with h | h
  · exact total_ring_le hG ht (by linarith)
  by_cases hn : 3 ≤ Fintype.card R
  · refine le_trans ?_ (final_63 hG hn h hu).1
    have hD := spareMass_nonneg (isSystem_partial hG)
    have hS := splitMass_nonneg (isSystem_partial hG)
    exact le_mul_of_one_le_right (ringZ_pos ht).le (Real.one_le_exp_iff.mpr (by positivity))
  · exact small hG (by omega) (by linarith)

/-- Equality for at least three rows and positive activity. -/
theorem total_pair_eq_iff (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 6300/1369) :
    Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p := by
  rcases le_total t 2 with h | h
  · exact total_ring_eq_iff hG hn ht (by linarith)
  · exact (final_63 hG hn h hu).2

theorem hard_pair_le [Nonempty R] (hG : IsSystem G μ)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 6300/1369) :
    let n := Fintype.card R
    ell t ^ n + (1 / ell t) ^ n ≤ count G μ (fun _ => 1/t) univ := by
  have hb := total_pair_le hG ht.le hu
  rw [count_scale ht, ring_scale _ ht] at hb
  exact (mul_le_mul_iff_right₀ (pow_pos ht (Fintype.card R))).mp hb

theorem hard_pair_eq_iff (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 6300/1369) :
    let n := Fintype.card R
    count G μ (fun _ => 1/t) univ = ell t ^ n + (1 / ell t) ^ n ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G μ p := by
  have he := total_pair_eq_iff hG hn ht hu
  rw [count_scale ht, ring_scale _ ht, mul_right_inj' (pow_pos ht (Fintype.card R)).ne'] at he
  exact he

theorem graph_pair_le [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 6300/1369) :
    ringZ (Fintype.card R) t ≤ ∑ x with IsChoice G univ x, (t/d) ^ #{i | x i ≠ none} := by
  refine (total_pair_le (CheckFree.isSystem_of_graph hd G rows degree) ht hu).trans_eq
    (sum_congr rfl fun x _ => ?_)
  rw [weight, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [div_eq_mul_inv]

end Weight
