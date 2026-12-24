module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# One link between two rows

The labels of the two rows have probabilities `p a` and `q b`, and `c a b` is the strength of the
conflict between `a` and `b`. Every label has a conflict of mean at most `1 / 2` with the other row.
Let the labels `b` have weights `u b`, and let `S a` be the mean over `b` of `(1 - c a b) * u b`.
Then the geometric mean of `S` is at least half the geometric mean of `u` (`log_link`).

For the proof let all means be less than `1 / 2` first. Then the equations
`G a b = 1 + (mean over b' of c a b' * G a b') + (mean over a' of c a' b * G a' b)` have a positive
solution, and `p a * q b * (1 - c a b) * G a b` is, up to a constant factor, a joint law of `a` and
`b` with the marginals `p` and `q`.
-/

@[expose] public section

namespace FactorTwo

open Finset

theorem sum_mul_pos {α : Type*} [Fintype α] {p y : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hy : ∀ a, 0 < y a) : 0 < ∑ a, p a * y a := by
  obtain ⟨a, _, ha⟩ : ∃ a ∈ univ, 0 < p a := by
    by_contra! h
    linarith [sum_nonpos h]
  exact sum_pos' (fun b _ ↦ mul_nonneg (hp b) (hy b).le) ⟨a, mem_univ a, mul_pos ha (hy a)⟩

theorem sum_mul_log_le {α : Type*} [Fintype α] {p y : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (hy : ∀ a, 0 < y a) :
    ∑ a, p a * Real.log (y a) ≤ Real.log (∑ a, p a * y a) := by
  simpa using strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := p) (p := y)
    (fun a _ ↦ hp a) h1 fun a _ ↦ hy a

variable {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ} {c : α → β → ℝ}

/-- The two means in the equations for `G`. -/
noncomputable def blockedMean (p : α → ℝ) (q : β → ℝ) (c : α → β → ℝ) :
    (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ) where
  toFun G x := ∑ b, q b * c x.1 b * G (x.1, b) + ∑ a, p a * c a x.2 * G (a, x.2)
  map_add' G H := by
    ext x
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t G := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring

theorem exists_solution (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (hc : ∀ a b, 0 ≤ c a b)
    (ha : ∀ a, ∑ b, q b * c a b < 1 / 2) (hb : ∀ b, ∑ a, p a * c a b < 1 / 2) :
    ∃ G : α × β → ℝ, (∀ x, 0 < G x) ∧ ∀ x, G x = 1 + blockedMean p q c G x := by
  rcases isEmpty_or_nonempty (α × β) with h | h
  · exact ⟨0, isEmptyElim, isEmptyElim⟩
  -- A solution for a right side `t ≥ 0` is not negative.
  have key (G : α × β → ℝ) (t : ℝ) (ht : 0 ≤ t) (h : ∀ x, G x = t + blockedMean p q c G x) :
      ∀ x, t ≤ G x ∧ 0 ≤ G x := by
    obtain ⟨x, hx⟩ := Finite.exists_min G
    have h1 : G x * (∑ b, q b * c x.1 b) ≤ ∑ b, q b * c x.1 b * G (x.1, b) := by
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hx _) (mul_nonneg (hq b) (hc _ b))
    have h2 : G x * (∑ a, p a * c a x.2) ≤ ∑ a, p a * c a x.2 * G (a, x.2) := by
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hx _) (mul_nonneg (hp a) (hc a _))
    have h3 : G x = t + (∑ b, q b * c x.1 b * G (x.1, b) + ∑ a, p a * c a x.2 * G (a, x.2)) := h x
    have h4 := ha x.1
    have h5 := hb x.2
    have h6 : 0 ≤ ∑ b, q b * c x.1 b := sum_nonneg fun b _ ↦ mul_nonneg (hq b) (hc _ b)
    have h7 : 0 ≤ ∑ a, p a * c a x.2 := sum_nonneg fun a _ ↦ mul_nonneg (hp a) (hc a _)
    have h8 : 0 ≤ G x := by
      by_contra! h9
      nlinarith
    have h9 : t ≤ G x := by nlinarith [mul_nonneg h8 h6, mul_nonneg h8 h7]
    exact fun y ↦ ⟨h9.trans (hx y), h8.trans (hx y)⟩
  have hinj : Function.Injective
      ((LinearMap.id : (α × β → ℝ) →ₗ[ℝ] (α × β → ℝ)) - blockedMean p q c) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    have h1 (x) : G x = 0 + blockedMean p q c G x := by
      have := congrFun hG x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, Pi.zero_apply] at this
      linarith
    have h2 (x) : (-G) x = 0 + blockedMean p q c (-G) x := by
      rw [map_neg, Pi.neg_apply, Pi.neg_apply, h1 x]
      ring
    ext x
    have h3 := (key G 0 le_rfl h1 x).1
    have h4 := (key (-G) 0 le_rfl h2 x).1
    rw [Pi.neg_apply] at h4
    exact le_antisymm (by simpa using h4) h3
  obtain ⟨G, hG⟩ := (LinearMap.injective_iff_surjective.mp hinj) fun _ ↦ 1
  have h1 (x) : G x = 1 + blockedMean p q c G x := by
    have := congrFun hG x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply] at this
    linarith
  exact ⟨G, fun x ↦ zero_lt_one.trans_le (key G 1 zero_le_one h1 x).1, h1⟩

theorem log_link_of_lt (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (hp1 : ∑ a, p a = 1)
    (hq1 : ∑ b, q b = 1) (hc : ∀ a b, 0 ≤ c a b) (hc1 : ∀ a b, c a b < 1)
    (ha : ∀ a, ∑ b, q b * c a b < 1 / 2) (hb : ∀ b, ∑ a, p a * c a b < 1 / 2)
    {u : β → ℝ} (hu : ∀ b, 0 < u b) :
    ∑ b, q b * Real.log (u b) - Real.log 2 ≤
      ∑ a, p a * Real.log (∑ b, q b * ((1 - c a b) * u b)) := by
  obtain ⟨G, hG0, hG⟩ := exists_solution hp hq hc ha hb
  set P : α → ℝ := fun a ↦ ∑ b, q b * c a b * G (a, b) with hP
  set Q : β → ℝ := fun b ↦ ∑ a, p a * c a b * G (a, b) with hQ
  have hG' (a b) : G (a, b) = 1 + P a + Q b := by
    rw [hG]
    simp only [blockedMean, LinearMap.coe_mk, AddHom.coe_mk, hP, hQ]
    ring
  set P' := ∑ a, p a * P a with hP'
  set Q' := ∑ b, q b * Q b with hQ'
  have hrow (a) : ∑ b, q b * (1 - c a b) * G (a, b) = 1 + Q' := by
    have h1 : ∑ b, q b * (1 - c a b) * G (a, b) = ∑ b, q b * G (a, b) - P a := by
      rw [hP, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ ↦ by ring
    have h2 : ∑ b, q b * G (a, b) = 1 + P a + Q' := by
      simp only [hG', mul_add, sum_add_distrib, ← sum_mul, hq1, hQ', one_mul, mul_one]
    linarith
  have hcol (b) : ∑ a, p a * (1 - c a b) * G (a, b) = 1 + P' := by
    have h1 : ∑ a, p a * (1 - c a b) * G (a, b) = ∑ a, p a * G (a, b) - Q b := by
      rw [hQ, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    have h2 : ∑ a, p a * G (a, b) = 1 + P' + Q b := by
      simp only [hG', mul_add, sum_add_distrib, ← sum_mul, hp1, hP', one_mul, mul_one]
    linarith
  have hPQ : P' = Q' := by
    have h1 : ∑ a, p a * ∑ b, q b * (1 - c a b) * G (a, b) =
        ∑ b, q b * ∑ a, p a * (1 - c a b) * G (a, b) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by ring
    simp only [hrow, hcol, ← sum_mul, hp1, hq1, one_mul] at h1
    linarith
  have hP0 : 0 ≤ P' := sum_nonneg fun a _ ↦ mul_nonneg (hp a) (sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (hq b) (hc a b)) (hG0 _).le)
  set T := 1 + P' with hT
  have hT0 : 0 < T := by linarith
  -- `D` is the density of the joint law, without the factor `1 - c`.
  set D : α → β → ℝ := fun a b ↦ G (a, b) / T with hD
  have hD0 (a b) : 0 < D a b := div_pos (hG0 _) hT0
  have hDrow (a) : ∑ b, q b * (1 - c a b) * D a b = 1 := by
    simp only [hD, ← mul_div_assoc, ← sum_div, hrow, ← hPQ]
    exact div_self hT0.ne'
  have hDcol (b) : ∑ a, p a * (1 - c a b) * D a b = 1 := by
    simp only [hD, ← mul_div_assoc, ← sum_div, hcol]
    exact div_self hT0.ne'
  have hDsq : ∑ a, p a * ∑ b, q b * (1 - c a b) * D a b * D a b ≤ 2 := by
    have h1 (a b) : D a b = (1 + P a + Q b) / T := by simp only [hD, hG']
    have h2 (a) : ∑ b, q b * (1 - c a b) * D a b * D a b =
        (1 + P a) / T + ∑ b, q b * (1 - c a b) * D a b * (Q b / T) := by
      have h3 : (1 + P a) / T = (∑ b, q b * (1 - c a b) * D a b) * ((1 + P a) / T) := by
        rw [hDrow, one_mul]
      rw [h3, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      nth_rw 2 [h1]
      ring
    have h3 : ∑ a, p a * ∑ b, q b * (1 - c a b) * D a b * (Q b / T) = Q' / T := by
      simp only [mul_sum]
      rw [sum_comm, hQ', sum_div]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [show q b * Q b / T = (∑ a, p a * (1 - c a b) * D a b) * (q b * Q b / T) by
        rw [hDcol, one_mul], sum_mul]
      exact sum_congr rfl fun a _ ↦ by ring
    have h4 : ∑ a, p a * ((1 + P a) / T) = 1 := by
      simp only [mul_div_assoc', ← sum_div, mul_add, mul_one, sum_add_distrib, hp1, ← hP']
      exact div_self hT0.ne'
    simp only [h2, mul_add, sum_add_distrib, h3, h4]
    rw [← hPQ]
    have : P' / T ≤ 1 := (div_le_one hT0).mpr (by linarith)
    linarith
  have hlog (a) : ∑ b, q b * (1 - c a b) * D a b * (Real.log (u b) - Real.log (D a b)) ≤
      Real.log (∑ b, q b * ((1 - c a b) * u b)) := by
    have h1 := sum_mul_log_le (p := fun b ↦ q b * (1 - c a b) * D a b) (y := fun b ↦ u b / D a b)
      (fun b ↦ mul_nonneg (mul_nonneg (hq b) (by linarith [hc1 a b])) (hD0 a b).le) (hDrow a)
      fun b ↦ div_pos (hu b) (hD0 a b)
    simp only [Real.log_div (hu _).ne' (hD0 a _).ne'] at h1
    refine h1.trans (le_of_eq (congrArg _ (sum_congr rfl fun b _ ↦ ?_)))
    have := (hD0 a b).ne'
    field_simp
  have hent (a b) : Real.log (D a b) ≤ Real.log 2 + D a b / 2 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (half_pos (hD0 a b))
    rw [Real.log_div (hD0 a b).ne' two_ne_zero] at h1
    linarith
  calc ∑ b, q b * Real.log (u b) - Real.log 2
      ≤ ∑ b, q b * Real.log (u b) - (Real.log 2 - 1) -
          (∑ a, p a * ∑ b, q b * (1 - c a b) * D a b * D a b) / 2 := by linarith
    _ = ∑ a, p a * ∑ b, q b * (1 - c a b) * D a b *
          (Real.log (u b) - (Real.log 2 + D a b / 2 - 1)) := by
        have h1 : ∑ a, p a * ∑ b, q b * (1 - c a b) * D a b * Real.log (u b) =
            ∑ b, q b * Real.log (u b) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun b _ ↦ ?_
          rw [show q b * Real.log (u b) =
            (∑ a, p a * (1 - c a b) * D a b) * (q b * Real.log (u b)) by rw [hDcol, one_mul],
            sum_mul]
          exact sum_congr rfl fun a _ ↦ by ring
        have h2 (a) : ∑ b, q b * (1 - c a b) * D a b *
              (Real.log (u b) - (Real.log 2 + D a b / 2 - 1)) =
            ∑ b, q b * (1 - c a b) * D a b * Real.log (u b) - (Real.log 2 - 1) -
              (∑ b, q b * (1 - c a b) * D a b * D a b) / 2 := by
          rw [show Real.log 2 - 1 = (∑ b, q b * (1 - c a b) * D a b) * (Real.log 2 - 1) by
            rw [hDrow, one_mul], sum_mul, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun b _ ↦ by ring
        rw [sum_congr rfl fun a _ ↦ congrArg (p a * ·) (h2 a)]
        simp only [mul_sub (p _), sum_sub_distrib, h1, ← sum_mul, hp1, one_mul, mul_div_assoc',
          ← sum_div]
    _ ≤ ∑ a, p a * Real.log (∑ b, q b * ((1 - c a b) * u b)) := by
        refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (le_trans ?_ (hlog a)) (hp a)
        refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (by linarith [hent a b]) ?_
        exact mul_nonneg (mul_nonneg (hq b) (by linarith [hc1 a b])) (hD0 a b).le

omit [Fintype α] in
/-- The mean of the labels that are left is positive. -/
theorem link_pos (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (hc1 : ∀ a b, c a b ≤ 1)
    (ha : ∀ a, ∑ b, q b * c a b ≤ 1 / 2) {u : β → ℝ} (hu : ∀ b, 0 < u b) (a : α) :
    0 < ∑ b, q b * ((1 - c a b) * u b) := by
  have h1 : 0 < ∑ b, q b * (1 - c a b) := by
    simp only [mul_sub, sum_sub_distrib, mul_one, hq1]
    linarith [ha a]
  obtain ⟨b, _, hb⟩ : ∃ b ∈ univ, 0 < q b * (1 - c a b) := by
    by_contra! h
    linarith [sum_nonpos h]
  refine sum_pos' (fun b _ ↦ ?_) ⟨b, mem_univ b, ?_⟩
  · exact mul_nonneg (hq b) (mul_nonneg (by linarith [hc1 a b]) (hu b).le)
  · rw [← mul_assoc]
    exact mul_pos hb (hu b)

/-- **One link.** -/
theorem log_link (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (hp1 : ∑ a, p a = 1)
    (hq1 : ∑ b, q b = 1) (hc : ∀ a b, 0 ≤ c a b) (hc1 : ∀ a b, c a b ≤ 1)
    (ha : ∀ a, ∑ b, q b * c a b ≤ 1 / 2) (hb : ∀ b, ∑ a, p a * c a b ≤ 1 / 2)
    {u : β → ℝ} (hu : ∀ b, 0 < u b) :
    ∑ b, q b * Real.log (u b) - Real.log 2 ≤
      ∑ a, p a * Real.log (∑ b, q b * ((1 - c a b) * u b)) := by
  let F (t : ℝ) : ℝ := ∑ a, p a * Real.log (∑ b, q b * ((1 - t * c a b) * u b))
  have hF : ContinuousAt F 1 := by
    refine tendsto_finsetSum _ fun a _ ↦ ContinuousAt.mul continuousAt_const
      (ContinuousAt.log (Continuous.continuousAt (by fun_prop)) ?_)
    simpa using (link_pos hq hq1 hc1 ha hu a).ne'
  have h : ∀ᶠ t in nhdsWithin 1 (Set.Iio 1), ∑ b, q b * Real.log (u b) - Real.log 2 ≤ F t := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    refine log_link_of_lt (c := fun a b ↦ t * c a b) hp hq hp1 hq1
      (fun a b ↦ mul_nonneg ht.1.le (hc a b)) (fun a b ↦ ?_) (fun a ↦ ?_) (fun b ↦ ?_) hu
    · nlinarith [ht.1, ht.2, hc a b, hc1 a b]
    · simp only [mul_left_comm _ t, ← mul_sum]
      nlinarith [ht.1, ht.2, ha a]
    · simp only [mul_left_comm _ t, ← mul_sum]
      nlinarith [ht.1, ht.2, hb b]
  have h2 := ge_of_tendsto (hF.tendsto.mono_left nhdsWithin_le_nhds) h
  simpa [F] using h2

end FactorTwo
