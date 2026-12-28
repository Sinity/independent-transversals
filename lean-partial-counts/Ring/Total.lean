import Ring.Component
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Equality in the comparison of total weights

The bound for every row is a hypothesis here, `RowBound`. It is a published theorem for
`0 < t ≤ 3.0708`, with a Lean proof in another project.
-/

open Finset Polynomial

namespace Ring

open ExactRows ExactRows.System

/-- The total weight of the ring with `n` rows. -/
noncomputable def ringQ (n : ℕ) (t : ℝ) : ℝ :=
  ((1 + √(1 + 4 * t)) / 2) ^ (2 * n) + ((√(1 + 4 * t) - 1) / 2) ^ (2 * n)

/-- In every system of `n` rows with loads at most one, every row is empty with at most the probability
in the ring with `n` rows. -/
def RowBound (t : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (G : System V n), (∀ x, G.load x ≤ 1) → ∀ i,
    vacant G i t / Q G t ≤
      (((1 + √(1 + 4 * t)) / 2) ^ (2 * n) - ((√(1 + 4 * t) - 1) / 2) ^ (2 * n)) /
        (√(1 + 4 * t) * ringQ n t)

variable {V : Type} [Fintype V] {n : ℕ}

/-- The total weight as a polynomial. -/
noncomputable def poly (G : System V n) : ℝ[X] :=
  open scoped Classical in ∑ k ∈ range (n + 1), C (G.T k) * X ^ k

lemma poly_eval (G : System V n) (t : ℝ) : (poly G).eval t = Q G t := by
  classical
  rw [Q_eq_sum, poly, eval_finsetSum]
  exact sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

lemma poly_coeff [DecidableEq V] (G : System V n) {k : ℕ} (hk : k ≤ n) :
    (poly G).coeff k = G.T k := by
  classical
  rw [poly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]

lemma Q_pos (G : System V n) {t : ℝ} (ht : 0 ≤ t) : 0 < Q G t := by
  classical
  have h : (1 : ℝ) = ∏ x ∈ (∅ : Finset V), t * G.w x := prod_empty.symm
  refine lt_of_lt_of_le one_pos ?_
  rw [h, Q]
  exact single_le_sum (f := fun s : Finset V ↦ ∏ x ∈ s, t * G.w x)
    (fun s _ ↦ prod_nonneg fun x _ ↦ mul_nonneg ht (G.pos x)) (by simp)

/-- The rows that stay empty, on average. -/
lemma sum_vacant (G : System V n) (t : ℝ) :
    ∑ i, vacant G i t = n * Q G t - t * (derivative (poly G)).eval t := by
  classical
  have h1 : t * (derivative (poly G)).eval t =
      ∑ s ∈ univ.filter fun s : Finset V ↦ (s : Set V).Pairwise G.ok, (#s : ℝ) * ∏ x ∈ s, t * G.w x := by
    have hs (s : Finset V) (h : s ∈ univ.filter fun s : Finset V ↦ (s : Set V).Pairwise G.ok) :
        #s ∈ range (n + 1) := by
      rw [mem_filter] at h
      rw [mem_range, Nat.lt_succ_iff, ← Fintype.card_fin n, ← card_univ]
      refine card_le_card_of_injOn G.row (fun _ _ ↦ mem_coe.mpr (mem_univ _)) fun x hx y hy e ↦ ?_
      by_contra hxy
      exact (h.2 hx hy hxy).1 e
    rw [← sum_fiberwise_of_maps_to hs, poly, derivative_sum, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have e : ((univ.filter fun s : Finset V ↦ (s : Set V).Pairwise G.ok).filter fun s ↦ #s = k) =
        G.sets k := by
      ext s
      rw [mem_filter, mem_filter, and_iff_right (mem_univ s), G.memS, and_comm]
    rw [e, derivative_C_mul_X_pow, System.T, eval_mul, eval_C, eval_pow, eval_X, sum_mul, sum_mul,
      mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [prod_mul_distrib, prod_const, (G.memS.mp hs).1]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [h1, Q, mul_sum, ← sum_sub_distrib]
  simp only [vacant, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hs : (s : Set V).Pairwise G.ok
  · simp only [hs, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← sub_mul]
    congr 1
    have hi : Set.InjOn G.row (s : Set V) := fun x hx y hy e ↦ by
      by_contra hxy
      exact (hs hx hy hxy).1 e
    have e : (univ.filter fun i ↦ ∀ x ∈ s, G.row x ≠ i) = univ \ s.image G.row := by
      ext i; simp
    have hle : #s ≤ n := by
      rw [← card_image_of_injOn hi]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [e, card_univ_sdiff, card_image_of_injOn hi, Fintype.card_fin, Nat.cast_sub hle]
  · simp [hs]

section
variable {t₀ : ℝ} (H : ∀ s, 0 < s → s ≤ t₀ → RowBound s) (G : System V n) (hd : ∀ x, G.load x ≤ 1)
include H hd

/-- The quotient by the ring increases. -/
lemma quotient_mono (hn : 2 ≤ n) [NeZero n] :
    MonotoneOn (fun t ↦ (poly G).eval t / (poly (split n 1 hn)).eval t) (Set.Icc 0 t₀) := by
  classical
  have hr := split_isRing n 1 hn
  have hpos (t : ℝ) (ht : 0 ≤ t) : (poly (split n 1 hn)).eval t ≠ 0 := by
    rw [poly_eval]; exact (Q_pos _ ht).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
    (ContinuousOn.div (poly G).continuousOn (Polynomial.continuousOn _) fun t ht ↦ hpos t ht.1)
    ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact ((poly G).differentiableAt.div (Polynomial.differentiableAt _)
      (hpos t ht.1.le)).differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have e := deriv_fun_div (poly G).differentiableAt (Polynomial.differentiableAt _) (hpos t ht.1.le)
    rw [e]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [Polynomial.deriv, Polynomial.deriv]
    have h1 (i : Fin n) : vacant G i t * Q (split n 1 hn) t ≤ vacant (split n 1 hn) i t * Q G t := by
      have := H t ht.1 ht.2.le V n G hd i
      rw [ringQ, ← vacant_div hr i ht.1.le] at this
      exact (div_le_div_iff₀ (Q_pos _ ht.1.le) (Q_pos _ ht.1.le)).mp this
    have h2 := sum_le_sum fun i (_ : i ∈ univ) ↦ h1 i
    rw [← sum_mul, ← sum_mul, sum_vacant, sum_vacant] at h2
    rw [poly_eval, poly_eval]
    refine nonneg_of_mul_nonneg_right (a := t) ?_ ht.1
    linarith

/-- **The total weight** is at least that of the ring of the same size. -/
theorem total_ge (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ t₀) : ringQ n t ≤ Q G t := by
  classical
  rcases hn.eq_or_lt with rfl | hn
  · have e := Real.sq_sqrt (show 0 ≤ 1 + 4 * t by linarith)
    rw [Q_eq_sum, sum_range_succ, sum_range_one, G.zero, G.one, ringQ]
    refine le_of_eq ?_
    push_cast
    linear_combination e / 2
  · have : NeZero n := ⟨by omega⟩
    have h := quotient_mono H G hd hn (Set.left_mem_Icc.mpr (ht.trans ht')) ⟨ht, ht'⟩ ht
    simp only [poly_eval] at h
    have h0 {W : Type} [Fintype W] (G : System W n) : Q G 0 = 1 := by
      classical
      rw [Q_eq_sum, sum_range_succ', sum_eq_zero fun k _ ↦ by simp, G.zero]
      simp
    rw [h0, h0, div_one, one_le_div (Q_pos _ ht), Q_sqrt (split_isRing n 1 hn) ht] at h
    exact h

/-- Equality at one activity forces all values of the ring. -/
theorem T_of_eq [DecidableEq V] (hn : 2 ≤ n) (h0 : 0 < t₀) (h : Q G t₀ = ringQ n t₀) {k : ℕ}
    (hk : k ≤ n) : G.T k = ringValue n k := by
  have : NeZero n := ⟨by omega⟩
  have hr := split_isRing n 1 hn
  have m := quotient_mono H G hd hn
  have key : ∀ t ∈ Set.Icc 0 t₀, (poly G).eval t = (poly (split n 1 hn)).eval t := by
    intro t ht
    have h1 := m ht (Set.right_mem_Icc.mpr h0.le) ht.2
    have h2 := total_ge H G hd (by omega) ht.1 ht.2
    simp only [poly_eval] at h1 ⊢
    rw [h, Q_sqrt hr h0.le, ← ringQ, div_self, div_le_one (Q_pos _ ht.1)] at h1
    · exact le_antisymm h1 (by rw [Q_sqrt hr ht.1]; exact h2)
    · rw [ringQ, ← Q_sqrt hr h0.le]; exact (Q_pos _ h0.le).ne'
  have e : poly G = poly (split n 1 hn) :=
    eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite h0).mono key)
  rw [← poly_coeff G hk, e, poly_coeff _ hk, T_eq hr hk]

end

end Ring
