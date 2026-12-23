module

public import EqualRows.Rows
import ClawFree.Factor
import ClawFree.Limit
public import ClawFree.Switch
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random vertices of a claw-free graph

The capacity form of the greedy bound gives the assumption of `div_pow_le_mixed_of_nonneg`, and the
exchange of pieces gives the log-concavity.
-/

public section

namespace ClawFree

open EqualRows Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The capacity bound for different rows. -/
private theorem prod_le_indepSum {n : ℕ} {p : Fin n → V → ℝ} (nonneg : ∀ i v, 0 ≤ p i v)
    (total : ∀ i, ∑ v, p i v = 1)
    (light : ∀ v, ∑ i, (p i v + ∑ u with G.Adj v u, p i u) ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : ∏ i, x i ≤ indepSum G n fun v ↦ ∑ i, p i v * x i := by
  have hq : ∀ v, 0 ≤ ∑ i, p i v := fun v ↦ sum_nonneg fun i _ ↦ nonneg i v
  have hw : ∀ v, 0 ≤ ∑ i, p i v * x i := fun v ↦
    sum_nonneg fun i _ ↦ mul_nonneg (nonneg i v) (hx i).le
  refine le_trans ?_ (prod_div_rpow_le_indepSum (q := fun v ↦ ∑ i, p i v) hq ?_ ?_ hw)
  · have h1 : ∏ i, x i = ∏ v, ∏ i, x i ^ p i v := by
      rw [prod_comm]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_sum_of_pos (hx i), total, Real.rpow_one]
    rw [h1]
    refine prod_le_prod₀ (fun v _ ↦ prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le _)
      fun v _ ↦ ?_
    rcases (hq v).eq_or_lt with h0 | h0
    · have h2 : ∀ i, p i v = 0 := fun i ↦
        (sum_eq_zero_iff_of_nonneg fun i _ ↦ nonneg i v).mp h0.symm i (mem_univ i)
      simp [h2]
    · have h2 := Real.geom_mean_le_arith_mean_weighted univ (fun i ↦ p i v / ∑ i, p i v) x
        (fun i _ ↦ div_nonneg (nonneg i v) h0.le) (by rw [← sum_div, div_self h0.ne'])
        fun i _ ↦ (hx i).le
      have h3 : ∑ i, p i v / (∑ i, p i v) * x i = (∑ i, p i v * x i) / ∑ i, p i v := by
        rw [sum_div]
        exact sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _
      rw [h3] at h2
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow
        (prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le _) h2 h0.le)
      rw [← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (hx i).le _]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hx i).le, div_mul_cancel₀ _ h0.ne']
  · rw [sum_comm, sum_congr rfl fun i _ ↦ total i]
    simp
  · intro v
    refine le_of_eq_of_le ?_ (light v)
    rw [sum_add_distrib, sum_comm (s := univ)]

private theorem indepSum_zero (w : V → ℝ) : indepSum G 0 w = 1 := by
  classical
  have h : ({S | G.IsNIndepSet 0 S} : Finset (Finset V)) = {∅} := by
    ext S
    rw [mem_filter_univ, mem_singleton, SimpleGraph.isNIndepSet_iff, card_eq_zero]
    exact ⟨And.right, fun h ↦ ⟨by simp [h], h⟩⟩
  rw [indepSum, h, sum_singleton, prod_empty]

/-- If the independent sets of size `k` have weight `0`, so do those of size `k + 1`. -/
private theorem indepSum_succ_eq_zero {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {k : ℕ}
    (h : indepSum G k w = 0) : indepSum G (k + 1) w = 0 := by
  classical
  have h' := (sum_eq_zero_iff_of_nonneg fun S _ ↦ prod_nonneg fun v _ ↦ hw v).mp h
  refine sum_eq_zero fun S hS ↦ ?_
  obtain ⟨hS, hcard⟩ := (SimpleGraph.isNIndepSet_iff ..).mp ((mem_filter_univ S).mp hS)
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp (by lia)
  rw [← mul_prod_erase S w hv, h' (S.erase v) ((mem_filter_univ _).mpr
    ⟨hS.mono (coe_subset.mpr (erase_subset v S)), by rw [card_erase_of_mem hv, hcard]; rfl⟩),
    mul_zero]

variable {ι : Type*} [Fintype ι] {c : V → ι}

open scoped Classical in
/-- **Random vertices of a claw-free graph.** The part of the `i`-th vertex is random with the
probabilities `a i`, and `ν` is a probability distribution in every part. -/
theorem factorial_div_le_of_isClawFree (hG : IsClawFree G) (edges : ∀ u v, G.Adj u v → c u = c v)
    {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) (hν1 : ∀ j, ∑ v with c v = j, ν v = 1) {n : ℕ}
    {a : Fin n → ι → ℝ} (ha : ∀ i j, 0 ≤ a i j) (ha1 : ∀ i, ∑ j, a i j = 1)
    (light : ∀ v, ∑ i, (a i (c v) * ν v + ∑ u with G.Adj v u, a i (c u) * ν u) ≤ 1) :
    (n.factorial : ℝ) / n ^ n ≤
      ∑ f : Fin n → V with NoConflict G f, ∏ i, (a i (c (f i)) * ν (f i)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [NoConflict]
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using ha1 ⟨0, hn⟩
  have hpart : ∀ j v, 0 ≤ part c ν j v := fun j v ↦ by
    unfold part
    split_ifs
    exacts [hν v, le_rfl]
  rw [sum_noConflict_eq_mixed edges]
  refine div_pow_le_mixed_of_nonneg (b := count G c ν)
    (fun j k ↦ mul_nonneg (Nat.cast_nonneg _) (indepSum_nonneg (hpart j)))
    (fun j ↦ by simp [count, indepSum_zero]) (fun j k h ↦ ?_) (fun j k ↦ ?_) ha fun x hx ↦ ?_
  · have h1 := (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [count, indepSum_succ_eq_zero (hpart j) h1, mul_zero]
  · have h1 := mul_le_mul_of_nonneg_left (indepSum_mul_le hG (hpart j) k)
      (by positivity : (0 : ℝ) ≤ (k + 1) * k.factorial ^ 2)
    simp only [count, Nat.factorial_succ]
    push_cast
    linarith
  · have h1 := prod_le_indepSum (G := G) (p := fun i v ↦ a i (c v) * ν v)
      (fun i v ↦ mul_nonneg (ha i _) (hν v)) (fun i ↦ ?_) light hx
    · rw [← List.ofFn_const, ← sum_noConflict_eq_mixed edges]
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [← sum_noConflict_prod]
      refine sum_congr rfl fun f _ ↦ prod_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_apply, sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [← sum_fiberwise univ c, ← ha1 i]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_one (a i j), ← hν1 j, mul_sum]
      exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]

end ClawFree
