module

public import ClearRows.NearRing.Equality
public import ClearRows.NearRing.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounds for systems near the ring

The half `A i` of row `i` is a finite set of labels, and the conditions bound the conflicts between
the halves from below.

* `coeff_le`, `choose_le`, `prob_le`: the lower bounds.
* `eq_ring`: equality in one coefficient holds only for the ring.
* `loss_le_gain`: one added conflict in the ring against one removed conflict.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {n : ℕ} [NeZero n]

/-- **One conflict in the ring.** The graph `G` is the ring, `G'` has one conflict more, and `G''`
lacks one conflict of the ring. -/
theorem loss_le_gain (hn : 3 ≤ n) {G G' G'' : SimpleGraph (ZMod n × Bool)} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] [DecidableRel G''.Adj] (hG : ∀ u v, G.Adj u v ↔ Next u v ∨ Next v u)
    {x y : ZMod n × Bool} (hxy : x.1 ≠ y.1)
    (hG' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) (i : ZMod n)
    (hle : ∀ u v, G''.Adj u v → G.Adj u v) (hi : ¬ G''.Adj (i, false) (i + 1, true)) (m : ℕ) :
    (total G - total G').coeff m ≤ 3 / 4 * (total G'' - total G).coeff m := by
  have h1 := gain_ring (by omega) hG i hle hi
  have h2 : Le (C (1 / 2) ^ n * total G - C (1 / 2) ^ n * total G')
      (C (1 / 4) * (C (1 / 2) ^ (n - 2) * (C (3 / 4) * (t * o 0 (n - 1))))) := by
    have hv : x.1.val ≠ y.1.val := fun h ↦ hxy (ZMod.val_injective n h)
    rcases hv.lt_or_gt with hv | hv
    · exact loss_ring hn hG hv hG'
    · exact loss_ring hn hG hv fun u v ↦ (hG' u v).trans (or_congr_right or_comm)
  have h3 := h1.coeff m
  have h4 := h2.coeff m
  rw [← mul_sub] at h3 h4
  simp only [← C_pow, coeff_C_mul] at h3 h4
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P : ZMod n → V → ℝ} {A : ZMod n → Finset V} {ε : ℝ}

/-- A system near the ring with the halves `A i`. -/
structure System (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod n → V → ℝ)
    (A : ZMod n → Finset V) (ε : ℝ) : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_one : ∀ i, ∑ u, P i u = 1
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  load : ∀ i u, P i u ≠ 0 →
    ∑ j ∈ univ.erase i, ∑ v, (if G.Adj u v then P j v else 0) ≤ 1 / 2
  right : ∀ i u, P i u ≠ 0 → u ∉ A i →
    (1 - ε) / 2 ≤ ∑ v ∈ A (i + 1), if G.Adj u v then P (i + 1) v else 0
  left : ∀ i v, P (i + 1) v ≠ 0 → v ∈ A (i + 1) →
    (1 - ε) / 2 ≤ ∑ u ∈ (A i)ᶜ, if G.Adj u v then P i u else 0

/-- The mean of `(1 + z) ^ u`, where `u` is the number of clear rows. -/
noncomputable def clearMean (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod n → V → ℝ) : ℝ[X] :=
  ∑ x : ZMod n → V, C (∏ i, P i (x i)) * (1 + X) ^ #(clear G x)

lemma system_gap (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    (h : System G P A ε) :
    Rows P (fun i u ↦ decide (u ∈ A i)) ∧
    0 ≤ missing G (fun i u ↦ decide (u ∈ A i)) P ∧
    surplus G (fun i u ↦ decide (u ∈ A i)) P ≤
      missing G (fun i u ↦ decide (u ∈ A i)) P ∧
    ∃ r > 0, ∀ m, r * missing G (fun i u ↦ decide (u ∈ A i)) P *
      (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1)) : ℝ[X]).coeff m ≤
        (clearMean G P).coeff m -
          ((1 + C (1 / 2) * X) ^ n + (C (1 / 2) * X) ^ n : ℝ[X]).coeff m := by
  have hR : Rows P (fun i u ↦ decide (u ∈ A i)) := by
    refine ⟨h.nonneg, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [sum_ite_mem] using h.half i
    · have e1 := sum_add_sum_compl (A i) (P i)
      rw [h.half, h.sum_one] at e1
      have e2 : ∑ u, (if decide (u ∈ A i) = true then 0 else P i u) = ∑ u ∈ (A i)ᶜ, P i u := by
        rw [← sum_filter_add_sum_filter_not univ (· ∈ A i)]
        simp [sum_ite, compl_eq_univ_sdiff, filter_notMem_eq_sdiff]
      rw [e2]
      linarith
  have split (S : Finset V) (p : V → ℝ) (Q : V → Prop) [DecidablePred Q] :
      ∑ v, (if v ∈ S ∧ ¬ Q v then p v else 0) = ∑ v ∈ S, p v - ∑ v ∈ S, if Q v then p v else 0 := by
    rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter,
      univ_inter, sum_eq_zero (s := {v | v ∉ S}) fun v hv ↦ by simp_all, add_zero]
    exact sum_congr rfl fun v hv ↦ by by_cases hQ : Q v <;> simp [hv, hQ]
  have hN : Near G (fun i u ↦ decide (u ∈ A i)) P ε := by
    refine ⟨fun i u hu hA ↦ ?_, fun i v hv hA ↦ ?_⟩
    · have e := split (A (i + 1)) (P (i + 1)) (G.Adj u)
      have := h.right i u hu (by simpa using hA)
      rw [h.half] at e
      simp only [decide_eq_true_eq]
      linarith
    · have e := split (A i)ᶜ (P i) (G.Adj · v)
      have := h.left i v hv (by simpa using hA)
      have e1 := sum_add_sum_compl (A i) (P i)
      rw [h.half, h.sum_one] at e1
      simp only [mem_compl] at e
      simp only [decide_eq_false_iff_not]
      linarith
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hg := growth_lt (n := n) h0 (by
    rwa [le_div_iff₀ (by nlinarith)] at h1)
  refine ⟨hR, missing_nonneg hR, mass_le hR (by omega) h.load,
    1 - 3 / 4 * growth ε n, by linarith, fun m ↦ ?_⟩
  have e1 := (gap hR hN h0 hn h.load).coeff m
  have e2 : (C (1 / 2) ^ n * (2 * c 0 n) : ℝ[X]) =
      (1 + C (1 / 2) * X) ^ n + (C (1 / 2) * X) ^ n := by
    rw [two_mul_c, mul_add, ← mul_pow, ← mul_pow, mul_add, ← C_mul]
    norm_num [add_comm]
  have e3 : mean (fun i u ↦ C (P i u)) (fun x ↦ w ^ #(clear G x)) =
      clearMean G P := by
    simp only [mean, clearMean, map_prod, w_eq]
  rw [e2, e3, coeff_C_mul, coeff_sub] at e1
  linarith

/-- **Theorem.** The mean of `(1 + z) ^ u` is at least that of the ring, which is
`(1 + z / 2) ^ n + (z / 2) ^ n`, in every coefficient. -/
theorem coeff_le (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) (h : System G P A ε)
    (m : ℕ) : ((1 + C (1 / 2) * X) ^ n + (C (1 / 2) * X) ^ n : ℝ[X]).coeff m ≤
      (clearMean G P).coeff m := by
  obtain ⟨-, h2, -, r, hr, h3⟩ := system_gap hn h0 h1 h
  have h4 : 0 ≤ (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1)) : ℝ[X]).coeff m := by
    have : Nonneg (C (1 / 2 : ℝ) ^ (n - 2) * (t * o 0 (n - 1))) :=
      ((Nonneg.C (by norm_num)).pow _).mul (Nonneg.t.mul (o0 _))
    simpa using (Le.coeff (p := 0) (by simpa [Le] using this) m)
  have := h3 m
  have := mul_nonneg (mul_nonneg hr.le h2) h4
  linarith

/-- **The case of equality.** If equality holds in one coefficient `m` with `1 ≤ m ≤ n`, then the
conflicts between labels of positive weight are exactly those of the ring. -/
theorem eq_ring (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) (h : System G P A ε)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n)
    (heq : (clearMean G P).coeff m =
      ((1 + C (1 / 2) * X) ^ n + (C (1 / 2) * X) ^ n : ℝ[X]).coeff m)
    {i j : ZMod n} (hij : i ≠ j) {u v : V} (hu : P i u ≠ 0) (hv : P j v ≠ 0) :
    G.Adj u v ↔ (j = i + 1 ∧ u ∉ A i ∧ v ∈ A j) ∨ (i = j + 1 ∧ v ∉ A j ∧ u ∈ A i) := by
  obtain ⟨hR, h2, h5, r, hr, h3⟩ := system_gap hn h0 h1 h
  have h4 := h3 m
  have h6 := gap_pos hm hm' hn
  rw [heq, sub_self] at h4
  have h7 : missing G (fun i u ↦ decide (u ∈ A i)) P = 0 := by
    refine le_antisymm ?_ h2
    by_contra! h8
    exact absurd h4 (mul_pos (mul_pos hr h8) h6).not_ge
  simpa using adj_iff hR h7 (h5.trans h7.le) hij hu hv

omit [DecidableEq V] in
private lemma coeff_clearMean (m : ℕ) : (clearMean G P).coeff m =
    ∑ x : ZMod n → V, (∏ i, P i (x i)) * ((#(clear G x)).choose m : ℝ) := by
  simp only [clearMean, finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow]

private lemma coeff_ring (n m : ℕ) :
    ((1 + C (1 / 2) * X) ^ n + (C (1 / 2) * X) ^ n : ℝ[X]).coeff m =
      n.choose m / 2 ^ m + if m = n then 1 / 2 ^ n else 0 := by
  have e : ((1 + C (1 / 2) * X) ^ n : ℝ[X]) = ((1 + X) ^ n : ℝ[X]).comp (C (1 / 2) * X) := by
    simp
  rw [coeff_add, e, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_pow, ← C_pow, coeff_C_mul,
    coeff_X_pow]
  split_ifs with hm
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

/-- **The binomial moments.** A random set of `m < n` rows is clear with probability at least
`1 / 2 ^ m`. -/
theorem choose_le (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) (h : System G P A ε)
    {m : ℕ} (hm : m < n) : (n.choose m / 2 ^ m : ℝ) ≤
      ∑ x : ZMod n → V, (∏ i, P i (x i)) * ((#(clear G x)).choose m : ℝ) := by
  have := coeff_le hn h0 h1 h m
  rwa [coeff_clearMean, coeff_ring, ite_eq_right hm.ne, add_zero] at this

/-- **No conflict.** The probability that no two chosen labels are in conflict is at least
`2 / 2 ^ n`. -/
theorem prob_le (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) (h : System G P A ε) :
    (2 / 2 ^ n : ℝ) ≤
      ∑ x : ZMod n → V, (∏ i, P i (x i)) * if ∀ i j, ¬ G.Adj (x i) (x j) then 1 else 0 := by
  have := coeff_le hn h0 h1 h n
  rw [coeff_clearMean, coeff_ring, ite_eq_left rfl, Nat.choose_self] at this
  refine (le_of_eq (by push_cast; ring)).trans (this.trans (le_of_eq ?_))
  refine sum_congr rfl fun x _ ↦ congrArg _ ?_
  have hc : #(clear G x) ≤ n := (card_filter_le _ _).trans (by simp [ZMod.card])
  split_ifs with hx
  · have : #(clear G x) = n := by simp [clear, hx, ZMod.card]
    simp [this]
  · have : #(clear G x) ≠ n := fun e ↦ hx fun i ↦ by
      have := (card_eq_iff_eq_univ ({i | ∀ j, ¬ G.Adj (x i) (x j)} : Finset (ZMod n))).mp
        (by rw [ZMod.card]; exact e)
      exact (mem_filter.mp (this ▸ mem_univ i)).2
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end ClearRows.NearRing
