module

public import ClearRows.NearRing.Gain
public import ClearRows.NearRing.Loss
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Systems near the ring

* `total_loss`: the mean loss from the conflicts that are not ring conflicts.
* `mass_le`: if all loads are at most one half, these conflicts have at most the probability of the
  missing ring conflicts.
* `gap`: the mean exceeds the value of the ring.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {n : ℕ} {ε : ℝ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- The probability of the conflicts between two rows that are not ring conflicts. -/
def extra (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool) (P : ZMod n → V → ℝ)
    (i k : ZMod n) : ℝ :=
  ∑ u, ∑ v, P i u * P k v * if Added G a i k u v then 1 else 0

omit [NeZero n] in
lemma extra_nonneg (h : Rows P a) (i k : ZMod n) : 0 ≤ extra G a P i k :=
  sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
    mul_nonneg (mul_nonneg (h.nonneg i u) (h.nonneg k v)) (by split_ifs <;> norm_num)

/-- The sum of the probabilities of the conflicts that are not ring conflicts. -/
def surplus (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)
    (P : ZMod n → V → ℝ) : ℝ :=
  ∑ p : ZMod n × ZMod n with p.1.val < p.2.val, extra G a P p.1 p.2

/-- **The loss.** -/
theorem total_loss (h : Rows P a) (hN : Near G a P ε) (hε : 0 ≤ ε) (h3 : 3 ≤ n) :
    Le (mean (fun i u ↦ C (P i u)) (fun x ↦ ∏ j, factor G a j (x j) (x (j + 1))) -
        mean (fun i u ↦ C (P i u)) fun x ↦ w ^ #(clear G x))
      (C (surplus G a P) * bound ε n) := by
  have h1 (x : ZMod n → V) : ∑ p ∈ added G a x, pairLoss G a p.1 p.2 x =
      ∑ p : ZMod n × ZMod n with p.1.val < p.2.val,
        C (if Added G a p.1 p.2 (x p.1) (x p.2) then 1 else 0) * pairLoss G a p.1 p.2 x := by
    rw [added, ← filter_filter, sum_filter]
    exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  refine Le.trans (q := ∑ p : ZMod n × ZMod n with p.1.val < p.2.val,
    mean (fun i u ↦ C (P i u)) fun x ↦
      C (if Added G a p.1 p.2 (x p.1) (x p.2) then 1 else 0) * pairLoss G a p.1 p.2 x) ?_ ?_
  · rw [← mean_sum, ← mean_sub]
    exact mean_le h fun x ↦ h1 x ▸ loss_le (by omega) x
  · rw [surplus, map_sum, sum_mul]
    refine Le.sum fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := fun e ↦ by simp [e] at hp
    exact pair_bound h hN hε h3 hne (e := fun u v ↦ if Added G a p.1 p.2 u v then 1 else 0)
      (fun u v ↦ by split_ifs <;> norm_num) fun u v huv ↦ by
        by_contra hc
        exact huv (ite_eq_right fun h ↦ h.2 hc)

/-- **The probability of the added conflicts.** -/
theorem mass_le (h : Rows P a) (hn : 2 ≤ n) (load : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2) :
    surplus G a P ≤ missing G a P := by
  have hne (j : ZMod n) : j + 1 ≠ j := by
    simpa using (cast_ne (n := n) (a := j.val) (b := j.val + 1) (by omega) (by omega)).symm
  let S := extra G a P
  have symm (i k : ZMod n) : S i k = S k i := by
    simp only [S, extra]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [mul_comm (P i v), if_congr ⟨Added.symm, Added.symm⟩ rfl rfl]
  -- The sum over the ordered pairs is twice the sum over the pairs.
  have h1 : ∑ i, ∑ k ∈ univ.erase i, S i k = 2 * surplus G a P := by
    have e1 : ∑ i, ∑ k ∈ univ.erase i, S i k =
        ∑ p : ZMod n × ZMod n, if p.1 ≠ p.2 then S p.1 p.2 else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_filter]
      exact sum_congr (by ext k; simp [eq_comm]) fun _ _ ↦ rfl
    have e2 (p : ZMod n × ZMod n) : (if p.1 ≠ p.2 then S p.1 p.2 else 0) =
        (if p.1.val < p.2.val then S p.1 p.2 else 0) +
          if p.2.val < p.1.val then S p.2 p.1 else 0 := by
      rcases lt_trichotomy p.1.val p.2.val with hl | hl | hl
      · have : p.1 ≠ p.2 := fun e ↦ hl.ne (by rw [e])
        simp [this, hl, hl.le]
      · simp [ZMod.val_injective n hl]
      · have : p.1 ≠ p.2 := fun e ↦ hl.ne (by rw [e])
        simp [this, hl, hl.le, symm p.1]
    have e3 : ∑ p : ZMod n × ZMod n, (if p.2.val < p.1.val then S p.2 p.1 else 0) =
        ∑ p : ZMod n × ZMod n, if p.1.val < p.2.val then S p.1 p.2 else 0 :=
      (Equiv.prodComm _ _).sum_comp fun p : ZMod n × ZMod n ↦
        if p.1.val < p.2.val then S p.1 p.2 else 0
    rw [e1, sum_congr rfl fun p _ ↦ e2 p, sum_add_distrib, e3, ← sum_filter, surplus, two_mul]
  -- The missing conflicts of a label.
  let R (i : ZMod n) (u : V) : ℝ := (∑ v, P (i + 1) v * lack G a i u v) +
    ∑ v, P (i - 1) v * lack G a (i - 1) v u
  have h2 (i : ZMod n) (u : V) (hu : P i u ≠ 0) :
      ∑ k ∈ univ.erase i, ∑ v, (if Added G a i k u v then P k v else 0) ≤ R i u := by
    -- The row with which `u` can have ring conflicts.
    obtain ⟨j, y, hji, hy, hR⟩ : ∃ j y, j ≠ i ∧
        (∀ k v, k ≠ i → (place i (a i u) = place k (a k v) ↔ k = j ∧ a k v = y)) ∧
          R i u = ∑ v, if a j v = y ∧ ¬ G.Adj u v then P j v else 0 := by
      cases hau : a i u
      · refine ⟨i + 1, true, hne i, fun k v hk ↦ ?_, ?_⟩
        · cases a k v <;> simp [place, hk.symm, eq_sub_iff_add_eq, eq_comm]
        · simp [R, lack, hau]
      · refine ⟨i - 1, false, fun e ↦ hne (i - 1) (by rw [sub_add_cancel, e]), fun k v hk ↦ ?_, ?_⟩
        · cases a k v <;> simp [place, hk.symm, eq_comm]
        · simp [R, lack, hau, G.adj_comm u]
    have e1 : ∑ v, (if a j v = y then P j v else 0) = 1 / 2 := by
      cases y
      · rw [← h.sum_false j]
        exact sum_congr rfl fun v _ ↦ by cases a j v <;> simp
      · exact h.sum_true j
    have e2 : ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) =
        ∑ k ∈ univ.erase i, ∑ v, (if Added G a i k u v then P k v else 0) +
          ∑ v, if a j v = y ∧ G.Adj u v then P j v else 0 := by
      rw [← sum_ite_eq_of_mem' (univ.erase i) j (fun k ↦ ∑ v, if a k v = y ∧ G.Adj u v then P k v
        else 0) (mem_erase.mpr ⟨hji, mem_univ _⟩), ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have this (v : V) := hy k v (ne_of_mem_erase hk)
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl, ← sum_add_distrib]
        refine sum_congr rfl fun v _ ↦ ?_
        have hAdd : Added G a i k u v ↔ G.Adj u v ∧ ¬ a k v = y :=
          and_congr_right fun _ ↦ not_congr ((this v).trans (and_iff_right rfl))
        by_cases hA : G.Adj u v <;> by_cases ha : a k v = y <;> simp [hAdd, hA, ha]
      · rw [ite_eq_right hkj, add_zero]
        exact sum_congr rfl fun v _ ↦ by simp [Added, this, hkj]
    have e3 : ∑ v, (if a j v = y then P j v else 0) =
        ∑ v, (if a j v = y ∧ G.Adj u v then P j v else 0) +
          ∑ v, if a j v = y ∧ ¬ G.Adj u v then P j v else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦ by
        by_cases hA : G.Adj u v <;> by_cases ha : a j v = y <;> simp [hA, ha]
    have := load i u hu
    linarith
  have h3 : ∑ i, ∑ k ∈ univ.erase i, S i k ≤ ∑ i, ∑ u, P i u * R i u := by
    refine sum_le_sum fun i _ ↦ ?_
    simp only [S, extra]
    rw [sum_comm]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases hu : P i u = 0
    · simp [hu]
    · rw [show ∑ k ∈ univ.erase i, ∑ v, P i u * P k v * (if Added G a i k u v then 1 else 0) =
        P i u * ∑ k ∈ univ.erase i, ∑ v, if Added G a i k u v then P k v else 0 by
          simp only [mul_sum, mul_ite, mul_one, mul_zero]]
      exact mul_le_mul_of_nonneg_left (h2 i u hu) (h.nonneg i u)
  have h4 : ∑ i, ∑ u, P i u * R i u = 2 * missing G a P := by
    have e1 : ∑ i, ∑ u, P i u * ∑ v, P (i + 1) v * lack G a i u v = missing G a P := by
      simp only [missing, mul_sum, mul_assoc]
    have e2 : ∑ i, ∑ u, P i u * ∑ v, P (i - 1) v * lack G a (i - 1) v u = missing G a P := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n))]
      simp only [Equiv.coe_addRight, add_sub_cancel_right, missing, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
    simp only [R, mul_add, sum_add_distrib, e1, e2, two_mul]
  linarith

/-- **The gap.** -/
theorem gap (h : Rows P a) (hN : Near G a P ε) (hε : 0 ≤ ε) (h3 : 3 ≤ n)
    (load : ∀ i u, P i u ≠ 0 →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2) :
    Le (C (missing G a P * (1 - 3 / 4 * growth ε n)) * (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))))
      (mean (fun i u ↦ C (P i u)) (fun x ↦ w ^ #(clear G x)) - C (1 / 2) ^ n * (2 * c 0 n)) := by
  have h1 := gain (G := G) h (by omega)
  have h2 := total_loss h hN hε h3
  have h4 := mass_le (G := G) h (by omega) load
  have h5 := (growth_pos hε n).le
  have h6 := o0 (n - 1)
  have e : mean (fun i u ↦ C (P i u)) (fun x ↦ w ^ #(clear G x)) - C (1 / 2) ^ n * (2 * c 0 n) -
      C (missing G a P * (1 - 3 / 4 * growth ε n)) * (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))) =
      (mean (fun i u ↦ C (P i u)) (fun x ↦ ∏ j, factor G a j (x j) (x (j + 1))) -
        C (1 / 2) ^ n * (2 * c 0 n) -
          C (missing G a P) * (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1)))) +
      (C (surplus G a P) * bound ε n -
        (mean (fun i u ↦ C (P i u)) (fun x ↦ ∏ j, factor G a j (x j) (x (j + 1))) -
          mean (fun i u ↦ C (P i u)) fun x ↦ w ^ #(clear G x))) +
      C ((missing G a P - surplus G a P) * (3 / 4 * growth ε n)) *
        (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))) := by
    rw [bound]
    simp only [C_mul, C_sub, C_1]
    ring
  rw [Le, e]
  refine (h1.sub.add h2.sub).add ?_
  have h7 : 0 ≤ (missing G a P - surplus G a P) * (3 / 4 * growth ε n) :=
    mul_nonneg (sub_nonneg.mpr h4) (by positivity)
  nn

omit [NeZero n] in
/-- The distance at which the gap is positive. -/
lemma growth_lt (hε : 0 ≤ ε) (h : ε * (7 * n * (n - 1)) ≤ 4) : 3 / 4 * growth ε n < 1 := by
  have h1 : growth ε n ≤ Real.exp (∑ i ∈ range n, i * ε) := by
    rw [growth, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h2 : ∑ i ∈ range n, (i : ℝ) * ε ≤ 2 / 7 := by
    have h3 (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) * 2 = n * (n - 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, add_mul, ih]
        push_cast
        ring
    rw [← sum_mul]
    linear_combination h / 14 + ε / 2 * h3 n
  have h4 : Real.exp (2 / 7) < 4 / 3 := by
    have h5 : Real.exp (2 / 7) ^ 7 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [h5]
    refine (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans ?_
    norm_num
  linarith [h1.trans (Real.exp_le_exp.mpr h2)]

lemma o_pos (k m : ℕ) (h : m < k) : 0 < (o 0 k).coeff m := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 := o0 k
    have h2 : Le (X ^ k + C 2 * o 0 k) (o 0 (k + 1)) := by
      rw [Le, o_succ, c_eq, w, show o 0 k + X ^ k + (1 + X) * o 0 k - (X ^ k + C 2 * o 0 k) =
        X * o 0 k by rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring]
      nn
    refine lt_of_lt_of_le ?_ (h2.coeff m)
    have h3 : 0 ≤ (o 0 k).coeff m := by simpa using (Le.coeff (p := 0) (by simpa [Le] using h1) m)
    rw [coeff_add, coeff_X_pow, coeff_C_mul]
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl | h4
    · simp only [ite_true]
      positivity
    · have := ih h4
      positivity

omit [NeZero n] in
lemma gap_pos {m : ℕ} (h1 : 1 ≤ m) (h : m ≤ n) (h3 : 3 ≤ n) :
    0 < (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1)) : ℝ[X]).coeff m := by
  have e : t * o 0 (n - 1) = X * (X * o 0 (n - 1) + C 2 * o 0 (n - 1)) := by
    rw [t]
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [← C_pow, coeff_C_mul, e, coeff_X_mul, coeff_add, coeff_C_mul]
  refine mul_pos (by positivity) ?_
  have nonneg (l : ℕ) : 0 ≤ (o 0 (n - 1)).coeff l := by
    simpa using (Le.coeff (p := 0) (by simpa [Le] using o0 (n - 1)) l)
  by_cases h4 : m < n - 1
  · have h5 := o_pos _ _ h4
    have h6 : 0 ≤ (X * o 0 (n - 1)).coeff m := by
      cases m with
      | zero => simp
      | succ m => simpa using nonneg m
    positivity
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    rw [coeff_X_mul]
    have h5 := o_pos (n - 1) l (by omega)
    have h6 := nonneg (l + 1)
    positivity

end ClearRows.NearRing
