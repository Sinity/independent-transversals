module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact

/-!
# The nearest random set

Let `F` be a family of subsets of a finite set `V`, closed under removing elements, and let `p ≥
0` be weights on `V`. Among all random members of `F` take one for which the probabilities `q v`
of the elements are nearest to `p`. Then `w = p - q` is nonnegative, and every member of `F` that
occurs with positive probability has the largest weight `∑ v ∈ S, w v` in `F`.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The probability that a random set with law `μ` contains `v`. -/
def marginal (μ : Finset V → ℝ) (v : V) : ℝ := ∑ S with v ∈ S, μ S

/-- `μ` is the law of a random member of `F`. -/
structure IsLaw (F : Finset (Finset V)) (μ : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ μ S
  supp : ∀ S, S ∉ F → μ S = 0
  total : ∑ S, μ S = 1

/-- The mean of `∑ v ∈ S, c v` over a random set `S`. -/
theorem sum_mul_marginal (μ : Finset V → ℝ) (c : V → ℝ) :
    ∑ v, marginal μ v * c v = ∑ S, μ S * ∑ v ∈ S, c v := by
  simp only [marginal, sum_mul, mul_sum]
  exact sum_comm' fun v S => by simp

omit [DecidableEq V] in
theorem isCompact_isLaw (F : Finset (Finset V)) : IsCompact {μ | IsLaw F μ} := by
  have eq : {μ | IsLaw F μ} = (⋂ S, {μ | 0 ≤ μ S}) ∩ (⋂ S, ⋂ (_ : S ∉ F), {μ | μ S = 0}) ∩
      {μ | ∑ S, μ S = 1} := by
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.supp⟩, h.total⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have closed : IsClosed {μ | IsLaw F μ} := by
    rw [eq]
    refine .inter (.inter ?_ ?_) ?_
    · exact isClosed_iInter fun S => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have box : IsCompact (Set.Icc (0 : Finset V → ℝ) 1) := isCompact_Icc
  refine box.of_isClosed_subset closed fun μ hμ => ⟨fun S => hμ.nonneg S, fun S => ?_⟩
  exact (single_le_sum (fun S _ => hμ.nonneg S) (mem_univ S)).trans hμ.total.le

/-- If `2 t a ≤ t ^ 2 b` for all `t` between `0` and `1`, then `a ≤ 0`. -/
theorem nonpos_of_forall_le {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, 0 < t → t ≤ 1 → 2 * t * a ≤ t ^ 2 * b) : a ≤ 0 := by
  by_contra! ha
  have pos : 0 < a + b := by linarith
  have ht : 0 < a / (a + b) := div_pos ha pos
  have h1 := h _ ht ((div_le_one pos).2 (by linarith))
  have h2 : 2 * a ≤ a / (a + b) * b := by
    refine le_of_mul_le_mul_left ?_ ht
    linarith
  have h3 : a / (a + b) * b ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    nlinarith
  linarith

/-- **The nearest random set.** There is a random member of `F` whose probabilities `q` satisfy
`q ≤ p`, and such that every set that occurs has the largest sum of `p - q` in `F`. -/
theorem exists_nearest {F : Finset (Finset V)} (hF : F.Nonempty)
    (down : ∀ S ∈ F, ∀ v, S.erase v ∈ F) {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∃ μ, IsLaw F μ ∧ (∀ v, marginal μ v ≤ p v) ∧ ∀ S, μ S ≠ 0 → ∀ T ∈ F,
      ∑ v ∈ T, (p v - marginal μ v) ≤ ∑ v ∈ S, (p v - marginal μ v) := by
  -- the law of a fixed member
  have fixed : ∀ T ∈ F, IsLaw F fun S => if S = T then 1 else 0 := fun T hT =>
    ⟨fun S => by split_ifs <;> norm_num,
      fun S hS => ite_eq_right fun h : S = T => hS (h ▸ hT), by simp⟩
  obtain ⟨T₀, hT₀⟩ := hF
  have cont : Continuous fun μ : Finset V → ℝ => ∑ v, (p v - marginal μ v) ^ 2 := by
    unfold marginal
    fun_prop
  obtain ⟨μ, hμ, least⟩ := (isCompact_isLaw F).exists_isMinOn ⟨_, fixed T₀ hT₀⟩ cont.continuousOn
  have hμ : IsLaw F μ := hμ
  set w : V → ℝ := fun v => p v - marginal μ v with hw
  -- no member is heavier than the mean
  have mean : ∀ T ∈ F, ∑ v ∈ T, w v ≤ ∑ v, marginal μ v * w v := by
    intro T hT
    let d : V → ℝ := fun v => (if v ∈ T then 1 else 0) - marginal μ v
    have key : ∑ v, w v * d v ≤ 0 := by
      refine nonpos_of_forall_le (b := ∑ v, d v ^ 2) (sum_nonneg fun v _ => sq_nonneg _)
        fun t ht ht1 => ?_
      let μ' : Finset V → ℝ := fun S => (1 - t) * μ S + t * if S = T then 1 else 0
      have law : IsLaw F μ' := by
        refine ⟨fun S => ?_, fun S hS => ?_, ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith) (hμ.nonneg S))
            (mul_nonneg ht.le ((fixed T hT).nonneg S))
        · simp only [μ', hμ.supp S hS, (fixed T hT).supp S hS, mul_zero, add_zero]
        · simp only [μ', sum_add_distrib, ← mul_sum, hμ.total, (fixed T hT).total]
          ring
      have shift : ∀ v, p v - marginal μ' v = w v - t * d v := by
        intro v
        have : marginal (fun S => if S = T then (1 : ℝ) else 0) v = if v ∈ T then 1 else 0 := by
          simp [marginal, sum_ite_eq']
        have e : marginal μ' v = (1 - t) * marginal μ v +
            t * marginal (fun S => if S = T then (1 : ℝ) else 0) v := by
          simp only [marginal, μ', sum_add_distrib, ← mul_sum]
        rw [e, this]
        simp only [hw, d]
        ring
      have h : ∑ v, w v ^ 2 ≤ ∑ v, (p v - marginal μ' v) ^ 2 := least law
      have e : ∑ v, (p v - marginal μ' v) ^ 2 =
          ∑ v, w v ^ 2 - 2 * t * ∑ v, w v * d v + t ^ 2 * ∑ v, d v ^ 2 := by
        simp only [shift, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
      linarith
    have e : ∑ v, w v * d v = ∑ v ∈ T, w v - ∑ v, marginal μ v * w v := by
      simp only [d, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      exact congrArg _ (sum_congr rfl fun v _ => mul_comm _ _)
    linarith
  -- so every set that occurs has the weight of the mean
  have attained : ∀ S, μ S ≠ 0 → ∑ v ∈ S, w v = ∑ v, marginal μ v * w v := by
    intro S hS
    set m := ∑ v, marginal μ v * w v with hm
    have zero : ∑ S, μ S * (m - ∑ v ∈ S, w v) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.total, one_mul]
      rw [← sum_mul_marginal, ← hm, sub_self]
    have nonneg : ∀ S ∈ univ, 0 ≤ μ S * (m - ∑ v ∈ S, w v) := by
      intro S _
      by_cases h : S ∈ F
      · exact mul_nonneg (hμ.nonneg S) (sub_nonneg.2 (mean S h))
      · rw [hμ.supp S h, zero_mul]
    have := (sum_eq_zero_iff_of_nonneg nonneg).1 zero S (mem_univ S)
    linarith [(mul_eq_zero.1 this).resolve_left hS]
  have mem : ∀ S, μ S ≠ 0 → S ∈ F := fun S hS => by_contra fun h => hS (hμ.supp S h)
  refine ⟨μ, hμ, fun v => ?_, fun S hS T hT => (mean T hT).trans (attained S hS).ge⟩
  by_contra! hv
  obtain ⟨S, hS, h0⟩ : ∃ S ∈ ({S | v ∈ S} : Finset (Finset V)), μ S ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero ((hp v).trans_lt hv).ne'
  have hvS : v ∈ S := (mem_filter.1 hS).2
  have h1 := mean _ (down S (mem S h0) v)
  rw [← attained S h0, ← add_sum_erase S w hvS] at h1
  have : 0 ≤ w v := by linarith
  simp only [hw] at this
  linarith

end Prescribed
