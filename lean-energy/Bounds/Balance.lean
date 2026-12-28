-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! From omitted-row inequalities to counts. The finite family is indexed by X.
No differentiability of a minimum or genericity of crossings is required. -/
noncomputable section
namespace Balance
open Finset Filter
open Set (Icc Ico Ici Ioi Icc_subset_Ici_self)
open scoped Topology Classical
variable {X I : Type*} [Fintype X]

def pot (q : X → ℝ) (b : X → X → I → ℝ) (J : Finset I) (x : X) (t : ℝ) :=
  ∑ y, q y * ∏ i ∈ J, (1 + t * b x y i)

theorem derivative (q : X → ℝ) (b : X → X → I → ℝ) (J : Finset I) (x : X)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pot q b J x)
      ((J.card * pot q b J x t - ∑ i ∈ J, pot q b (J.erase i) x t) / t) t := by
  let F (y : X) (i : I) (u : ℝ) := 1 + u * b x y i
  have hd (y : X) (i : I) (_ : i ∈ J) : HasDerivAt (F y i) (b x y i) t := by
    simpa [F] using (((hasDerivAt_id' t).mul_const (b x y i)).const_add 1)
  have D := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    (HasDerivAt.fun_finsetProd (hd y)).const_mul (q y)
  convert D using 1
  · rfl
  unfold pot
  rw [div_eq_iff ht.ne', ← nsmul_eq_mul, ← Finset.sum_const (s := J), ← sum_sub_distrib]
  simp only [mul_sum, sum_mul, smul_eq_mul]
  rw [sum_comm (s := Finset.univ)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_prod_erase J (fun j => 1 + t * b x y j) hi]
  dsimp [F]
  ring

variable [Nonempty X]

/-- At a tie it suffices to find one active branch with nonpositive right derivative. -/
theorem fence (f : X → ℝ → ℝ) {a z K : ℝ} (haz : a ≤ z)
    (hc : ∀ x, ContinuousOn (f x) (Icc a z))
    (start : ∃ x, f x a ≤ K)
    (step : ∀ t ∈ Ico a z, ∃ x, (∀ y, f x t ≤ f y t) ∧
      ∃ v ≤ (0 : ℝ), HasDerivWithinAt (f x) v (Ici t) t) :
    ∃ x, f x z ≤ K := by
  let m := fun t => Finset.univ.inf' univ_nonempty fun x => f x t
  have ml (x : X) (t : ℝ) : m t ≤ f x t := Finset.inf'_le _ (mem_univ x)
  have cm : ContinuousOn m (Icc a z) :=
    ContinuousOn.finset_inf'_apply univ_nonempty fun x _ => hc x
  obtain ⟨w, hw⟩ := start
  have bound : ∀ ⦃t⦄, t ∈ Icc a z → m t ≤ K := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => K)
      (B' := fun _ => 0) cm ((ml w a).trans hw) continuousOn_const
      (fun t _ => (hasDerivAt_const t K).hasDerivWithinAt) ?_
    intro t ht r hr
    obtain ⟨x, hx, v, hv, hd⟩ := step t ht
    have eq : m t = f x t := le_antisymm (ml x t) (Finset.le_inf' _ _ fun y _ => hx y)
    apply (hd.liminf_right_slope_le (hv.trans_lt hr)).mp
    filter_upwards [self_mem_nhdsWithin] with u hu h
    apply lt_of_le_of_lt _ h
    rw [slope_def_field, slope_def_field, eq]
    exact div_le_div_of_nonneg_right (sub_le_sub (ml x u) le_rfl) (sub_nonneg.mpr (le_of_lt hu))
  obtain ⟨x, _, he⟩ := Finset.exists_mem_eq_inf' univ_nonempty fun x => f x z
  exact ⟨x, le_trans (le_of_eq he.symm) (bound ⟨haz, le_rfl⟩)⟩

/-- Use H(t) = t^(-n) exp(-n G(t)) for G(t) the tail integral of g(t)/t.
At breakpoints use the piece to the right. -/
theorem envelope (q : X → ℝ) (b : X → X → I → ℝ) (J : Finset I)
    (H g : ℝ → ℝ) {a K : ℝ} (ha : 0 < a)
    (hp : ∀ t ≥ a, 0 < H t)
    (hc : ContinuousOn H (Ici a))
    (hd : ∀ t ≥ a, HasDerivWithinAt H
      (H t * J.card * (g t - 1) / t) (Ici t) t)
    (start : ∃ x, H a * pot q b J x a ≤ K)
    (profile : ∀ t ≥ a, ∃ x, (∀ y, pot q b J x t ≤ pot q b J y t) ∧
      J.card * g t * pot q b J x t ≤ ∑ i ∈ J, pot q b (J.erase i) x t)
    {z : ℝ} (hz : a ≤ z) : ∃ x, H z * pot q b J x z ≤ K := by
  refine fence (fun x u => H u * pot q b J x u) hz ?_ start ?_
  · intro x
    exact (hc.mono Icc_subset_Ici_self).mul fun u hu =>
      (derivative q b J x (ha.trans_le hu.1)).continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨x, hx, hr⟩ := profile t ht.1
  have ht0 := ha.trans_le ht.1
  have hh := hp t ht.1
  refine ⟨x, fun y => mul_le_mul_of_nonneg_left (hx y) hh.le, _, ?_,
    (hd t ht.1).mul (derivative q b J x ht0).hasDerivWithinAt⟩
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hr hh.le]

variable {Y : Type*}

def mass (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I) (y : X) :=
  ∏ i ∈ J, μ i (w y i)

def matchRate (w : X → I → Y) (μ : I → Y → ℝ) (x y : X) (i : I) :=
  if w x i = w y i then (μ i (w y i))⁻¹ else 0

omit [Nonempty X] in
theorem diagonal (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I)
    (hμ : ∀ i ∈ J, ∀ y, 0 < μ i (w y i)) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    t ^ J.card ≤ pot (mass w μ J) (matchRate w μ) J x t := by
  unfold pot mass
  refine le_trans ?_ (Finset.single_le_sum (f := fun y =>
    (∏ i ∈ J, μ i (w y i)) * ∏ i ∈ J, (1 + t * matchRate w μ x y i)) ?_ (mem_univ x))
  · rw [← prod_mul_distrib, ← Finset.prod_const (s := J)]
    apply Finset.prod_le_prod₀ (fun _ _ => ht)
    intro i hi
    have hm := hμ i hi x
    simp only [matchRate, ↓reduceIte]
    rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hm.ne', mul_one]
    exact le_add_of_nonneg_left hm.le
  · intro y _
    apply mul_nonneg (prod_nonneg fun i hi => (hμ i hi y).le)
    apply prod_nonneg
    intro i hi
    apply add_nonneg zero_le_one (mul_nonneg ht _)
    unfold matchRate
    split
    · exact inv_nonneg.mpr (hμ i hi y).le
    · exact le_rfl

/-- A profile for just the product-mass target suffices. The two inputs
from combinatorics are the initial potential and the omitted-row sum.
The scalar certificate supplies the integrating factor and its endpoint. -/
theorem weighted_count (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I)
    (hμ : ∀ i ∈ J, ∀ y, 0 < μ i (w y i))
    (H g : ℝ → ℝ) {a C : ℝ} (ha : 0 < a)
    (hp : ∀ t ≥ a, 0 < H t)
    (hc : ContinuousOn H (Ici a))
    (hd : ∀ t ≥ a, HasDerivWithinAt H
      (H t * J.card * (g t - 1) / t) (Ici t) t)
    (limit : Tendsto (fun t => H t * t ^ J.card) atTop (𝓝 1))
    (start : ∃ x, H a * pot (mass w μ J) (matchRate w μ) J x a ≤
      C ^ J.card * ∑ y, mass w μ J y)
    (profile : ∀ t ≥ a, ∃ x,
      (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤
        pot (mass w μ J) (matchRate w μ) J y t) ∧
      J.card * g t * pot (mass w μ J) (matchRate w μ) J x t ≤
        ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t) :
    1 ≤ C ^ J.card * ∑ y, ∏ i ∈ J, μ i (w y i) := by
  apply le_of_tendsto limit
  filter_upwards [eventually_ge_atTop a] with t ht
  obtain ⟨x, hx⟩ := envelope _ _ J H g ha hp hc hd start profile ht
  exact le_trans (mul_le_mul_of_nonneg_left (diagonal w μ J hμ x (ha.le.trans ht))
    (hp t ht).le) hx

/-- The rational lower test at the upper endpoint certifies the improved
correction throughout an interval. B is the positive root at t. -/
theorem correction {t u y B c : ℝ} (ht : 0 ≤ t) (hu : t ≤ u)
    (hy : 0 ≤ y) (test : y * (1 + u + y) ≤ 1)
    (hb : 0 < B) (root : B ^ 2 + (1 + t) * B = 1)
    (ct : c ≤ t) (cy : c ≤ 2 * y * (1 + y) / (2 + u)) :
    let s := 1 / (1 + 2*t - c)
    0 < s ∧ s ≤ 1 / (1+t) ∧
      s ≤ (1+s) * (2+t) / 2 * (1 / (1+t)) * ((1-B) / (t+(1-B))) := by
  have yb : y ≤ B := by
    by_contra! h
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hu),
      mul_pos (sub_pos.mpr h) (show 0 < 1+t+y+B by positivity)]
  have bl : 0 < 1-B := by nlinarith [mul_nonneg ht hb.le, sq_pos_of_pos hb]
  have cb : c * (2+t) ≤ 2 * B * (1+B) := by
    have hu0 := ht.trans hu
    apply (le_div_iff₀ (show 0 < 2+t by positivity)).mp
    apply cy.trans
    exact div_le_div₀ (by positivity) (by nlinarith [mul_self_le_mul_self hy yb])
      (by positivity) (by linarith)
  have den : 0 < 1 + 2*t - c := by linarith
  dsimp only
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith), ?_⟩
  have core : 2 * (1+t) * (t+(1-B)) ≤ (2+2*t-c) * (2+t) * (1-B) := by
    nlinarith only [mul_le_mul_of_nonneg_right cb bl.le,
      congrArg (fun r : ℝ => (1+t-B)*r) root]
  have dp : 0 < t+(1-B) := by positivity
  field_simp
  linarith only [core]

#print axioms derivative
#print axioms fence
#print axioms envelope
#print axioms diagonal
#print axioms weighted_count
#print axioms correction
end Balance

namespace Balance
open Filter Finset
open scoped Topology Classical
/-- One word, one row of unit mass, zero profile, start at one.
This tests all hypotheses, including the normalization at infinity. -/
theorem singleton_check : (1 : ℝ) ≤ 2 ^ ({()} : Finset Unit).card *
    ∑ _y : Unit, ∏ _i ∈ ({()} : Finset Unit), (1 : ℝ) := by
  apply weighted_count (fun (_ : Unit) (_ : Unit) => ()) (fun _ _ => 1) {()}
    (by intros; norm_num) (fun t => t⁻¹) (fun _ => 0) (a := 1) (C := 2) (by norm_num)
  · intro t ht
    exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  · intro t ht
    exact (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    convert (hasDerivAt_inv ht0.ne').hasDerivWithinAt using 1
    simp
    ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [ht.ne']
  · exact ⟨(), by norm_num [pot, mass, matchRate]⟩
  · intro t _
    exact ⟨(), fun y => by cases y; exact le_rfl, by simp [pot, mass]⟩
#print axioms singleton_check
end Balance

namespace Balance
open Finset
/-- Uniform specialization of the weighted conclusion. D may be any
strict upper rounding of the certified constant C. -/
theorem strict_count {X I : Type*} [Fintype X] (J : Finset I) (hn : J.card ≠ 0)
    {d C D : ℝ} (hd : 0 < d) (hc : 0 < C) (hD : C < D)
    (bound : 1 ≤ C ^ J.card * ∑ _y : X, ∏ _i ∈ J, (1 / d)) :
    (d / D) ^ J.card < (Fintype.card X : ℝ) := by
  have cmp := pow_lt_pow_left₀ (div_lt_div_of_pos_left hd hc hD)
    (div_nonneg hd.le (hc.trans hD).le) hn
  apply cmp.trans_le
  rw [div_pow, div_le_iff₀ (pow_pos hc _)]
  rw [sum_const, prod_const, card_univ, nsmul_eq_mul, div_pow, one_pow,
    ← mul_assoc, ← div_eq_mul_one_div, le_div_iff₀ (pow_pos hd _), one_mul,
    mul_comm (C ^ J.card)] at bound
  exact bound
#print axioms strict_count
end Balance

namespace Balance
open Finset Filter
open Set (Ici)
open scoped Topology Classical
/-- Transfer a continuous tail primitive and a palette bound A to the count.
Only right derivatives are used, so a finite table of pieces need not
agree in slope at a breakpoint. -/
theorem count_from_tail {X I Y : Type*} [Fintype X] [Nonempty X]
    (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I)
    (hμ : ∀ i ∈ J, ∀ y, 0 < μ i (w y i))
    (G g : ℝ → ℝ) {a A : ℝ} (ha : 0 < a)
    (hc : ContinuousOn G (Ici a))
    (hd : ∀ t ≥ a, HasDerivWithinAt G (-g t / t) (Ici t) t)
    (limit : Tendsto G atTop (𝓝 0))
    (start : ∃ x, pot (mass w μ J) (matchRate w μ) J x a ≤
      A ^ J.card * ∑ y, mass w μ J y)
    (profile : ∀ t ≥ a, ∃ x,
      (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤
        pot (mass w μ J) (matchRate w μ) J y t) ∧
      J.card * g t * pot (mass w μ J) (matchRate w μ) J x t ≤
        ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t) :
    1 ≤ (Real.exp (-G a) / a * A) ^ J.card * ∑ y, ∏ i ∈ J, μ i (w y i) := by
  let H := fun t => (Real.exp (-G t) / t) ^ J.card
  have hp (t : ℝ) (ht : a ≤ t) : 0 < H t :=
    pow_pos (div_pos (Real.exp_pos _) (ha.trans_le ht)) _
  refine weighted_count w μ J hμ H g ha hp ?_ ?_ ?_ ?_ profile
  · exact (hc.neg.rexp.div continuousOn_id (fun _ ht => (ha.trans_le ht).ne')).pow _
  · intro t ht
    have ht0 := ha.trans_le ht
    have D := ((hd t ht).neg.exp.fun_div (hasDerivAt_id' t).hasDerivWithinAt ht0.ne').fun_pow J.card
    unfold H
    convert D using 1
    cases J.card with
    | zero => simp
    | succ k =>
      simp only [Pi.neg_apply, Nat.succ_sub_one, pow_succ]
      field_simp
  · have L := limit.neg.rexp.pow J.card
    simp only [neg_zero, Real.exp_zero, one_pow] at L
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [H]
    rw [← mul_pow, div_mul_cancel₀ _ ht.ne']
  · obtain ⟨x, hx⟩ := start
    refine ⟨x, ?_⟩
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (hp a le_rfl).le
#print axioms count_from_tail
end Balance
