module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import ConstantNine.Weigh

@[expose] public section

/-!
# One stage

Every label is marked with probability `1 - exp (-k / (2 * d))`. The probability that moves that
only install marked labels do not lead from `X` to a transversal with at most `δ * n` unmarked rows
is at most `exp (n * exponent δ k k')`. Here `k' < k` belongs to the smaller probability with which
the marks are compared.
-/

namespace ConstantNine

open Finset Function ConstantTen Transversals Real

/-- The cost of a row that the search reaches. -/
noncomputable def cost (k k' : ℝ) : ℝ := log (k ^ 2 / (2 * k')) + 1 / 100000

theorem exp_neg_le {κ : ℝ} (h : 17 ≤ κ) : exp (-κ) ≤ 1 / 100000 := by
  have h1 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  calc
    _ ≤ exp ((17 : ℕ) * (-1)) := exp_le_exp.2 (by push_cast; linarith)
    _ = exp (-1) ^ 17 := exp_natCast_mul _ _
    _ ≤ (1 / 2) ^ 17 := pow_le_pow_left₀ (exp_pos _).le h1 _
    _ ≤ _ := by norm_num

/-- The probability of a mark is concave in the rate. -/
theorem markProb_ge {d : ℕ} (hd : 1 ≤ d) {k k' : ℝ} (hk' : 0 < k') (hk : k' ≤ k) :
    k' / k * markProb d k ≤ markProb d k' := by
  have hk0 : 0 < k := hk'.trans_le hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := convexOn_exp.2 (Set.mem_univ (-(k / (2 * d)))) (Set.mem_univ 0)
    (by positivity : 0 ≤ k' / k) (sub_nonneg.2 ((div_le_one hk0).2 hk)) (by ring)
  have h2 : k' / k * -(k / (2 * d)) = -(k' / (2 * d)) := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, h2] at h1
  unfold markProb
  linarith

theorem numbers {d : ℕ} (hd : 1 ≤ d) {k k' : ℝ} (hk' : 0 < k') (hk : 17 ≤ (k - k') / 2)
    (hc : 0 ≤ cost k k') :
    Numbers d (markProb d k) (markProb d k') ((k - k') / 2) (cost k k') := by
  have hk0 : 0 < k := by linarith
  have hkk : k' ≤ k := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hp, hp1, hpk⟩ := markProb_bounds hd hk0.le
  obtain ⟨hq, hq1, -⟩ := markProb_bounds hd hk'.le
  refine ⟨hp, hp1, hq, hq1, by linarith, hc, ?_, ?_⟩
  · unfold markProb
    rw [sub_sub_cancel, sub_sub_cancel, ← exp_add]
    congr 1
    field_simp
    ring
  set p := markProb d k
  set κ := (k - k') / 2
  set s := k' / k
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hk0).2 hkk
  have e1 : exp (-cost k k') = 2 * k' / k ^ 2 * exp (-(1 / 100000)) := by
    rw [cost, neg_add, exp_add, exp_neg (log _), exp_log (by positivity), inv_div]
  let l := s * exp (-(1 / 100000))
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := 
    (mul_le_of_le_one_left (exp_pos _).le hs1).trans (exp_le_one_iff.2 (by norm_num))
  let u := exp (-κ) * l
  have hu : 0 < u := by positivity
  have hκ := exp_neg_le hk
  have huκ : u ≤ 1 / 100000 := (mul_le_of_le_one_right (exp_pos _).le hl1).trans hκ
  have h1 : d * (p * exp (-(κ + cost k k'))) ≤ u := by
    rw [neg_add, exp_add, e1]
    calc
      _ = (2 * d * p) * (exp (-κ) * (k' / k ^ 2 * exp (-(1 / 100000)))) := by ring
      _ ≤ k * (exp (-κ) * (k' / k ^ 2 * exp (-(1 / 100000)))) := by gcongr
      _ = u := by simp only [u, l, s]; field_simp
  have h2 : exp (d * (p * exp (-(κ + cost k k')))) - 1 ≤ u * (1 + u) := by
    have h3 := (abs_le.1 (abs_exp_sub_one_sub_id_le
      (by rw [abs_of_pos hu]; linarith : |u| ≤ 1))).2
    have h4 := exp_le_exp.2 h1
    nlinarith
  have h3 : exp κ * (u * (1 + u)) ≤ s := by
    have e2 : exp κ * u = l := by
      simp only [u]
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have e3 : 1 + u ≤ exp (1 / 100000) := by linarith [add_one_le_exp (1 / 100000 : ℝ)]
    calc
      _ = l * (1 + u) := by rw [← mul_assoc, e2]
      _ ≤ l * exp (1 / 100000) := by gcongr
      _ = s := by
        simp only [l]
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  calc
    _ ≤ p * exp κ * (u * (1 + u)) := by gcongr
    _ = p * (exp κ * (u * (1 + u))) := by ring
    _ ≤ p * s := by gcongr
    _ = s * p := mul_comm _ _
    _ ≤ _ := markProb_ge hd hk' hkk

/-- The exponent of the failure probability, per row. -/
noncomputable def exponent (δ k k' : ℝ) : ℝ :=
  cost k k' - δ * (cost k k' + (k - k') / 2 + log δ - log (1 - δ)) - log (1 - δ)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {X : ι → κ}

theorem bad_le (h : Closed G d F) (hX : X ∈ F) {δ k k' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hk' : 0 < k') (hk : 17 ≤ (k - k') / 2) (hc : 0 ≤ cost k k')
    (hθ : 0 ≤ cost k k' + (k - k') / 2 + log δ - log (1 - δ))
    [DecidablePred fun P ↦ ¬ Good F X (δ * Fintype.card ι) P] :
    ∑ P with ¬ Good F X (δ * Fintype.card ι) P, bern (markProb d k) P ≤
      exp (Fintype.card ι * exponent δ k k') := by
  classical
  have N := numbers h.pos hk' hk hc
  set p := markProb d k
  set q := markProb d k'
  set b := (k - k') / 2
  set c := cost k k'
  set θ := c + b + log δ - log (1 - δ) with hθe
  set n := Fintype.card ι
  let ord : ι × κ → ℕ := fun v ↦ Fintype.equivFin (ι × κ) v
  have ho : Injective ord := fun a b e ↦ (Fintype.equivFin (ι × κ)).injective (Fin.ext e)
  let T (R : Finset ι) : Finset (ι × κ) := R.image fun i ↦ (i, X i)
  have h1δ : 0 < 1 - δ := by linarith
  refine (cover_weight _ (bern_nonneg N.p0 N.p1) _ ({R | δ * n < #R} : Finset (Finset ι))
    (fun R ↦ ends G ord (T R) R ∅ ∅) fun P hP ↦ ?_).trans ?_
  · obtain ⟨Y, hY, hYX, hr⟩ := search h hX ord P
    refine ⟨unmarked P Y, mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_ends.2 ⟨empty_subset _, disjoint_empty_right _, by rwa [union_empty]⟩⟩
    by_contra! hcon
    have hP' : ¬ Good F X (δ * n) P := by simpa using hP
    exact hP' ⟨Y, hY, hYX, hcon⟩
  have one (R : Finset ι) (hR : δ * n < #R) :
      ∑ P ∈ ends G ord (T R) R ∅ ∅, bern p P ≤
        exp (n * (c - δ * θ)) * (δ / (1 - δ)) ^ #R := by
    refine (ends_le h ho N (T₀ := T R) card_image_le R ∅ ∅ (by simp)).trans ?_
    have e : (δ / (1 - δ)) ^ #R = exp (#R * (log δ - log (1 - δ))) := by
      rw [← log_div hδ.ne' h1δ.ne', exp_natCast_mul, exp_log (by positivity)]
    rw [weight, card_empty, pow_zero, pow_zero, one_mul, one_mul, e, ← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_right hR.le hθ
    push_cast
    nlinarith
  refine (sum_le_sum fun R hR ↦ one R (mem_filter.1 hR).2).trans ?_
  have h2 : 0 ≤ δ / (1 - δ) := by positivity
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity).trans_eq ?_
  have h3 : ∑ R : Finset ι, (δ / (1 - δ)) ^ #R = exp (n * -log (1 - δ)) := by
    have h4 := sum_pow_mul_eq_add_pow (δ / (1 - δ)) 1 (univ : Finset ι)
    simp only [one_pow, mul_one, powerset_univ, card_univ] at h4
    rw [h4, exp_natCast_mul, exp_neg, exp_log h1δ]
    congr 1
    field_simp
    ring
  rw [← mul_sum, h3, ← exp_add, exponent]
  congr 1
  simp only [hθe]
  ring

end ConstantNine
