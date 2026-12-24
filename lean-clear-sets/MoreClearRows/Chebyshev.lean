module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.Algebra.Polynomial
public import MoreClearRows.Evaluate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# A bound for weighted matching polynomials

* `chebyshev_le`: for weights `v e` in `[0, 1 / 2]` with sum at most `1` at every point, and
  `1 ≤ x`, the matching polynomial with the weights `v e ^ 2` is at least
  `T n x / 2 ^ (n - 1)`, where `T n` is the Chebyshev polynomial.
* `chebyshev_eq`: equality for the cycle with all weights `1 / 2`.
-/

@[expose] public section

namespace MoreClearRows

open Finset Polynomial ClearRows.Links

variable {I : Type*} [DecidableEq I]

/-- The polynomial of a ring in the variable `x`. -/
lemma pow_mul_add_pow {A B x c : ℝ} (h1 : c * (A + B) = x) (h2 : 4 * (c ^ 2 * (A * B)) = 1)
    (n : ℕ) : c ^ n * (A ^ n + B ^ n) = 2 * (1 / 2) ^ n * (Chebyshev.T ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp [h1]
  | more n ih1 ih2 =>
    have h3 : (Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)).eval x =
        2 * x * (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval x - (Chebyshev.T ℝ (n : ℤ)).eval x := by
      push_cast
      rw [Chebyshev.T_add_two]
      simp
    have h4 : c ^ (n + 2) * (A ^ (n + 2) + B ^ (n + 2)) =
        c * (A + B) * (c ^ (n + 1) * (A ^ (n + 1) + B ^ (n + 1))) -
          c ^ 2 * (A * B) * (c ^ n * (A ^ n + B ^ n)) := by ring
    rw [h4, ih1, ih2, h3, h1, show c ^ 2 * (A * B) = 1 / 4 by linarith]
    ring

lemma two_mul_half_pow {n : ℕ} (hn : n ≠ 0) : 2 * (1 / 2 : ℝ) ^ n = 1 / 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one, pow_succ, one_div_pow]
  ring

omit [DecidableEq I] in
lemma continuous_matchingSum (c : Sym2 I → ℝ) (s : Finset I) :
    Continuous fun x : ℝ ↦ matchingSum x c s := by
  unfold matchingSum
  fun_prop

/-- **The bound for weighted matching polynomials.** -/
theorem chebyshev_le {v : Sym2 I → ℝ} {s : Finset I} (hs : s.Nonempty)
    (h0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ v s(i, j))
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v s(i, j) ≤ 1 / 2)
    (h2 : ∀ i ∈ s, ∑ j ∈ s.erase i, v s(i, j) ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    (Chebyshev.T ℝ #s).eval x / 2 ^ (#s - 1) ≤ matchingSum x (fun e ↦ -v e ^ 2) s := by
  have hn : #s ≠ 0 := hs.card_ne_zero
  have hsys : System (fun i j ↦ v s(i, j) ^ 2) (fun i j ↦ v s(i, j)) s := by
    refine ⟨fun i j ↦ by rw [Sym2.eq_swap], fun i _ j _ _ ↦ sq_nonneg _, h0,
      fun i _ j _ _ ↦ ?_, fun i hi j hj hij ↦ ?_, h2⟩
    · rw [Sym2.eq_swap (a := j), sq]
    · nlinarith [h0 i hi j hj hij, h1 i hi j hj hij]
  suffices key : Set.Ioi 1 ⊆ {x : ℝ | (Chebyshev.T ℝ #s).eval x / 2 ^ (#s - 1) ≤
      matchingSum x (fun e ↦ -v e ^ 2) s} by
    have hc := isClosed_le ((Chebyshev.T ℝ #s).continuous.div_const (2 ^ (#s - 1)))
      (continuous_matchingSum (fun e ↦ -v e ^ 2) s)
    exact closure_minimal key hc (by rwa [closure_Ioi, Set.mem_Ici])
  intro x (hx : 1 < x)
  have hd : 0 < x ^ 2 - 1 := by nlinarith
  set c := √(x ^ 2 - 1)
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have hc2 : c ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hd.le
  have hz : 0 ≤ x / c - 1 := by
    rw [sub_nonneg, one_le_div hc]
    nlinarith
  have h3 : c * (1 + (x / c - 1)) = x := by
    field_simp
    ring
  have h4 : c ^ 2 * ((1 + (x / c - 1)) ^ 2 - 1) = 1 := by
    linear_combination (c * (1 + (x / c - 1)) + x) * h3 - hc2
  have h5 := mul_nonneg (pow_nonneg hc.le #s)
    (eval_nonneg (bound (#s + 1) _ _ _ hsys (Nat.lt_succ_self _)) hz)
  have h6 : a.eval (x / c - 1) + b.eval (x / c - 1) = 1 + (x / c - 1) := by
    rw [← eval_add]
    exact eval_w _
  have h7 : 4 * (a.eval (x / c - 1) * b.eval (x / c - 1)) = (1 + (x / c - 1)) ^ 2 - 1 := by
    have h8 := congrArg (eval (x / c - 1)) two_mul_u
    rw [eval_sub, eval_pow, eval_w, eval_one, ClearRows.Links.u] at h8
    simp only [eval_mul, eval_ofNat] at h8
    linear_combination h8
  rw [eval_sub, mul_sub, eval_mu (q := fun e ↦ v e ^ 2) h3 h4 s, ClearRows.Links.ring,
    ite_eq_right hn, eval_add, eval_pow, eval_pow, pow_mul_add_pow (by rw [h6, h3])
      (by linear_combination h4 + c ^ 2 * h7), two_mul_half_pow hn] at h5
  simp only [one_mul] at h5
  rw [Set.mem_ofPred_eq]
  linarith [one_div_mul_eq_div (2 ^ (#s - 1) : ℝ) ((Chebyshev.T ℝ #s).eval x)]

/-! ### The cycle -/

/-- The weights `1 / 2` on the pairs of neighbours in the cycle `0, 1, …, n - 1`. -/
noncomputable def cycleWeight (n : ℕ) (e : Sym2 ℕ) : ℝ :=
  open scoped Classical in if ∃ i < n, e = s(i, (i + 1) % n) then 1 / 2 else 0

lemma cycleWeight_eq {n i j : ℕ} (hij : i < j) (hj : j < n) :
    cycleWeight n s(i, j) = if j = i + 1 ∨ (i = 0 ∧ j + 1 = n) then 1 / 2 else 0 := by
  rw [cycleWeight]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨l, hl, h⟩
    rcases (Nat.succ_le_of_lt hl).eq_or_lt with h1 | h1
    · rw [show l + 1 = n from h1, Nat.mod_self, Sym2.eq_iff] at h
      omega
    · rw [Nat.mod_eq_of_lt h1, Sym2.eq_iff] at h
      omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨i, by omega, by rw [Nat.mod_eq_of_lt hj]⟩
    · exact ⟨j, hj, by rw [Nat.mod_self, Sym2.eq_swap]⟩

/-- The cycle satisfies the condition of `chebyshev_le`. -/
lemma sum_cycleWeight_le {n i : ℕ} (hi : i ∈ range n) :
    ∑ j ∈ (range n).erase i, cycleWeight n s(i, j) ≤ 1 := by
  have hi := mem_range.mp hi
  have key (j : ℕ) (hj : j ∈ (range n).erase i) : cycleWeight n s(i, j) ≤
      (if j = (if i + 1 = n then 0 else i + 1) then (1 / 2 : ℝ) else 0) +
        if j = (if i = 0 then n - 1 else i - 1) then 1 / 2 else 0 := by
    obtain ⟨h1, h2⟩ := mem_erase.mp hj
    have h2 := mem_range.mp h2
    rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
    · rw [Sym2.eq_swap, cycleWeight_eq h3 hi]
      split_ifs <;> first | omega | norm_num
    · rw [cycleWeight_eq h3 h2]
      split_ifs <;> first | omega | norm_num
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  split_ifs <;> norm_num

lemma cycleWeight_mem (n : ℕ) (e : Sym2 ℕ) : 0 ≤ cycleWeight n e ∧ cycleWeight n e ≤ 1 / 2 := by
  rw [cycleWeight]
  split_ifs <;> norm_num

/-- A path of `k` points in the cycle. -/
lemma matchingSum_path (x : ℝ) {n : ℕ} (k a : ℕ) (h : a + k ≤ n) (h' : 0 < a) :
    matchingSum x (fun e ↦ -cycleWeight n e ^ 2) (Ico a (a + k)) =
      (Chebyshev.U ℝ k).eval x / 2 ^ k := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero => simp [matchingSum_empty]
  | one =>
    rw [matchingSum_eq (left_mem_Ico.mpr (Nat.lt_succ_self a))]
    simp [matchingSum_empty]
  | more k ih1 ih2 =>
    have e1 : (Ico a (a + (k + 2))).erase a = Ico (a + 1) (a + 1 + (k + 1)) := by
      ext j
      simp only [mem_erase, mem_Ico]
      omega
    have e2 : (Ico (a + 1) (a + 1 + (k + 1))).erase (a + 1) = Ico (a + 2) (a + 2 + k) := by
      ext j
      simp only [mem_erase, mem_Ico]
      omega
    have h3 : (Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval x =
        2 * x * (Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x - (Chebyshev.U ℝ (k : ℤ)).eval x := by
      push_cast
      rw [Chebyshev.U_add_two]
      simp
    rw [matchingSum_eq (left_mem_Ico.mpr (by omega)), e1, ih2 (a + 1) (by omega) (by omega),
      sum_eq_single_of_mem (a + 1) (mem_Ico.mpr (by omega)) fun j hj hja ↦ by
        have hj := mem_Ico.mp hj
        rw [cycleWeight_eq (by omega) (by omega), ite_eq_right (by omega)]
        ring,
      e2, ih1 (a + 2) (by omega) (by omega), cycleWeight_eq (by omega) (by omega),
      ite_eq_left (.inl rfl), h3]
    field_simp
    ring

/-- **Equality for the cycle.** -/
theorem chebyshev_eq (x : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    matchingSum x (fun e ↦ -cycleWeight n e ^ 2) (range n) =
      (Chebyshev.T ℝ n).eval x / 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e0 : (range (m + 3)).erase 0 = Ico 1 (1 + (m + 2)) := by
    ext j
    simp only [mem_erase, mem_range, mem_Ico]
    omega
  have e1 : (Ico 1 (1 + (m + 2))).erase 1 = Ico 2 (2 + (m + 1)) := by
    ext j
    simp only [mem_erase, mem_Ico]
    omega
  have e2 : (Ico 1 (1 + (m + 2))).erase (m + 2) = Ico 1 (1 + (m + 1)) := by
    ext j
    simp only [mem_erase, mem_Ico]
    omega
  have h3 : (Chebyshev.T ℝ ((m + 3 : ℕ) : ℤ)).eval x =
      x * (Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ)).eval x -
        (Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x := by
    have := congrArg (eval x) (Chebyshev.T_eq_X_mul_U_sub_U ℝ ((m + 1 : ℕ) : ℤ))
    push_cast at this ⊢
    rw [eval_sub, eval_mul, eval_X] at this
    convert this using 3 <;> ring_nf
  rw [matchingSum_eq (mem_range.mpr (by omega : 0 < m + 3)), e0,
    matchingSum_path x (m + 2) 1 (by omega) one_pos,
    ← sum_subset (s₁ := {1, m + 2}) (fun j hj ↦ by
      rw [mem_insert, mem_singleton] at hj
      exact mem_Ico.mpr (by omega)) fun j hj hj' ↦ by
        have hj := mem_Ico.mp hj
        rw [mem_insert, mem_singleton] at hj'
        rw [cycleWeight_eq (by omega) (by omega), ite_eq_right (by omega)]
        ring,
    sum_pair (by omega), e1, e2, matchingSum_path x (m + 1) 2 (by omega) two_pos,
    matchingSum_path x (m + 1) 1 (by omega) one_pos, cycleWeight_eq (by omega) (by omega),
    cycleWeight_eq (by omega) (by omega), ite_eq_left (.inl rfl), ite_eq_left (.inr ⟨rfl, rfl⟩), h3,
    show m + 3 - 1 = m + 2 by omega]
  field_simp
  ring

end MoreClearRows
