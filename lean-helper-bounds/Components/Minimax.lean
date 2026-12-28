import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finite minimax lemma, proved by minimizing the sum of the squares of the excesses. -/

namespace Components

open Finset

variable {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]

/-- If every weight on `T` has an `s` with mean value at most `c`, one law on `S` is good for every
element of `T`. -/
theorem exists_law (K : S → T → ℝ) (c : ℝ)
    (h : ∀ Q : T → ℝ, (∀ τ, 0 ≤ Q τ) → ∃ s, ∑ τ, Q τ * K s τ ≤ c * ∑ τ, Q τ) :
    ∃ P : S → ℝ, (∀ s, 0 ≤ P s) ∧ ∑ s, P s = 1 ∧ ∀ τ, ∑ s, P s * K s τ ≤ c := by
  classical
  let u : (S → ℝ) → T → ℝ := fun P τ ↦ ∑ s, P s * K s τ - c
  let f : (S → ℝ) → ℝ := fun P ↦ ∑ τ, max (u P τ) 0 ^ 2
  have hf : Continuous f := by
    simp only [f, u]
    fun_prop
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨P, hP, hmin⟩ := (isCompact_stdSimplex ℝ S).exists_isMinOn
    ⟨Pi.single s₀ 1, single_mem_stdSimplex ℝ s₀⟩ hf.continuousOn
  refine ⟨P, hP.1, hP.2, ?_⟩
  let Q : T → ℝ := fun τ ↦ max (u P τ) 0
  have hQ (τ) : 0 ≤ Q τ := le_max_right _ _
  obtain ⟨s, hs⟩ := h Q hQ
  let v : T → ℝ := fun τ ↦ K s τ - c - u P τ
  have key (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
      0 ≤ 2 * e * ∑ τ, Q τ * v τ + e ^ 2 * ∑ τ, v τ ^ 2 := by
    let P' : S → ℝ := fun x ↦ (1 - e) * P x + e * (if x = s then 1 else 0)
    have h1 : P' ∈ stdSimplex ℝ S := by
      refine ⟨fun x ↦ add_nonneg (mul_nonneg (by linarith) (hP.1 x)) (mul_nonneg he ?_), ?_⟩
      · split_ifs <;> norm_num
      · simp only [P', sum_add_distrib, ← mul_sum, hP.2]
        simp
    have h2 (τ) : u P' τ = u P τ + e * v τ := by
      have : ∑ x, P' x * K x τ = (1 - e) * ∑ x, P x * K x τ + e * K s τ := by
        simp only [P', add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
        simp
      simp only [u, v, this]
      ring
    have h3 : f P ≤ f P' := hmin h1
    have h4 : f P' ≤ ∑ τ, (Q τ ^ 2 + 2 * e * (Q τ * v τ) + e ^ 2 * v τ ^ 2) := by
      refine sum_le_sum fun τ _ ↦ ?_
      rw [h2]
      have a1 : u P τ ≤ Q τ := le_max_left _ _
      have a2 := hQ τ
      rcases max_cases (u P τ + e * v τ) 0 with ⟨m, m'⟩ | ⟨m, m'⟩
      · rw [m]
        have a3 : Q τ ^ 2 + 2 * e * (Q τ * v τ) + e ^ 2 * v τ ^ 2 = (Q τ + e * v τ) ^ 2 := by ring
        rw [a3]
        exact pow_le_pow_left₀ m' (by linarith) 2
      · rw [m]
        nlinarith [sq_nonneg (Q τ + e * v τ)]
    simp only [sum_add_distrib, ← mul_sum] at h4
    have h5 : f P = ∑ τ, Q τ ^ 2 := rfl
    linarith
  have hB : 0 ≤ ∑ τ, v τ ^ 2 := sum_nonneg fun τ _ ↦ sq_nonneg _
  have hA : 0 ≤ ∑ τ, Q τ * v τ := by
    by_contra! hn
    set A := ∑ τ, Q τ * v τ
    set B := ∑ τ, v τ ^ 2
    have hd : 0 < B - A := by linarith
    have k := key (-A / (B - A)) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).2 (by linarith))
    have e1 : 2 * (-A / (B - A)) * A + (-A / (B - A)) ^ 2 * B =
        (-A / (B - A)) * (A * (B - 2 * A) / (B - A)) := by
      field_simp
      ring
    rw [e1] at k
    have p1 : 0 < -A / (B - A) := div_pos (by linarith) hd
    have p2 : A * (B - 2 * A) / (B - A) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by linarith)) hd
    linarith [mul_neg_of_pos_of_neg p1 p2]
  have hq : ∑ τ, Q τ * v τ = ∑ τ, Q τ * K s τ - c * ∑ τ, Q τ - ∑ τ, Q τ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    have : Q τ * u P τ = Q τ ^ 2 := by
      rcases max_cases (u P τ) 0 with ⟨m, _⟩ | ⟨m, _⟩ <;> simp only [Q, m] <;> ring
    simp only [v]
    linarith
  have h0 : ∑ τ, Q τ ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun τ _ ↦ sq_nonneg _)
  intro τ
  have h1 := (sum_eq_zero_iff_of_nonneg fun τ _ ↦ sq_nonneg (Q τ)).1 h0 τ (mem_univ τ)
  have h2 : u P τ ≤ Q τ := le_max_left _ _
  have h3 : Q τ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  simp only [u] at h2
  linarith

end Components
