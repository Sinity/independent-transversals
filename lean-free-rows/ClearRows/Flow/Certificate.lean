module

public import ClearRows.Certificates.Basic
public import ClearRows.Flow.Goal
public import ClearRows.Flow.System

/-!
# The inequality (D) as a sum of nonnegative polynomials

For a choice with `h` conflicts, `t ^ h` is a product over the pairs of rows, and its expansion in
powers of `1 - t` has the products of conflict indicators as coefficients. The left side of (D) is
then expanded in the products `t ^ k * (1 - t) ^ (N - k)`, where `N` is the number of pairs of rows.

* `neg_lhs_eq`: the result, `-n! * lhs = ∑ k, t ^ k * (1 - t) ^ (N - k) * mean (goal k)`.
-/

@[expose] public section

namespace ClearRows.Flow

open Finset Polynomial

/-- The left side of (D). -/
noncomputable def lhs (n : ℕ) (F : ℝ[X]) (t : ℝ) : ℝ :=
  4 * t * (1 - t) * F.derivative.derivative.eval t +
    (2 * (1 - t) + 4 * (n - 1) * t) * F.derivative.eval t - n * (n - 1) * F.eval t

lemma lhs_add (n : ℕ) (F F' : ℝ[X]) (t : ℝ) : lhs n (F + F') t = lhs n F t + lhs n F' t := by
  simp only [lhs, derivative_add, eval_add]
  ring

lemma lhs_C_mul (n : ℕ) (a : ℝ) (F : ℝ[X]) (t : ℝ) : lhs n (C a * F) t = a * lhs n F t := by
  simp only [lhs, derivative_C_mul, eval_mul, eval_C]
  ring

lemma lhs_sum {ι : Type*} (n : ℕ) (s : Finset ι) (F : ι → ℝ[X]) (t : ℝ) :
    lhs n (∑ i ∈ s, F i) t = ∑ i ∈ s, lhs n (F i) t := by
  simp only [lhs, derivative_sum, eval_finsetSum, mul_sum, sum_add_distrib, sum_sub_distrib]

lemma lhs_one_sub_pow (n j : ℕ) (t : ℝ) : lhs n ((1 - X) ^ j) t =
    (4 * j * (j - 1) - 4 * (n - 1) * j) * (1 - t) ^ (j - 1) +
      (4 * (n - 1) * j - 4 * j * (j - 1) - 2 * j - n * (n - 1)) * (1 - t) ^ j := by
  rcases j with _ | _ | j
  · simp [lhs]
  · simp [lhs]
    ring
  · simp [lhs, derivative_pow]
    ring

/-- A power of `1 - t` as a combination of the products `t ^ k * (1 - t) ^ (N - k)`. -/
lemma one_sub_pow_eq {m N : ℕ} (h : m ≤ N) (t : ℝ) :
    (1 - t) ^ (N - m) = ∑ k ∈ range (N + 1), t ^ k * (1 - t) ^ (N - k) * (m.choose k : ℝ) := by
  have h1 := add_pow t (1 - t) m
  rw [add_sub_cancel, one_pow] at h1
  have h2 : (1 - t) ^ (N - m) = (∑ k ∈ range (m + 1), t ^ k * (1 - t) ^ (m - k) *
      (m.choose k : ℝ)) * (1 - t) ^ (N - m) := by rw [← h1, one_mul]
  rw [← sum_subset (range_subset_range.mpr (Nat.succ_le_succ h)) fun k _ hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero], h2, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have : N - k = m - k + (N - m) := by have := mem_range.mp hk; omega
  rw [this, pow_add]
  ring

lemma sum_goalCoeff (n : ℕ) {N j : ℕ} (hj : j ≤ N) (t : ℝ) :
    -((-1) ^ j * lhs n ((1 - X) ^ j) t) =
      ∑ k ∈ range (N + 1), t ^ k * (1 - t) ^ (N - k) * (goalCoeff n N k j : ℝ) := by
  have sign : ((bif Nat.beq (Nat.mod j 2) 0 then -1 else 1 : ℤ) : ℝ) = -(-1) ^ j := by
    change ((bif Nat.beq (j % 2) 0 then -1 else 1 : ℤ) : ℝ) = _
    rcases Nat.even_or_odd j with h | h
    · rw [Nat.even_iff.mp h, h.neg_one_pow]
      simp
    · rw [Nat.odd_iff.mp h, h.neg_one_pow]
      simp
  have e1 : (4 * j * (j - 1) - 4 * (n - 1) * j) * (1 - t) ^ (j - 1) =
      ∑ k ∈ range (N + 1), t ^ k * (1 - t) ^ (N - k) *
        ((4 * j * (j - 1) - 4 * (n - 1) * j) * ((N + 1 - j).choose k : ℝ)) := by
    rcases j with _ | j
    · simp
    · have h := one_sub_pow_eq (m := N + 1 - (j + 1)) (N := N) (by omega) t
      rw [show N - (N + 1 - (j + 1)) = j + 1 - 1 by omega] at h
      rw [h, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
  have e2 := one_sub_pow_eq (m := N - j) (N := N) (by omega) t
  rw [show N - (N - j) = j by omega] at e2
  rw [lhs_one_sub_pow, e1, e2, mul_sum, ← sum_add_distrib, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [goalCoeff, Int.cast_mul, sign]
  push_cast
  ring

lemma length_le_of_mem_subsets {L S : List Pair} (h : S ∈ subsets L) : S.length ≤ L.length := by
  induction L generalizing S with
  | nil => simp_all [subsets]
  | cons e L ih =>
    simp only [subsets, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨S, h, rfl⟩
    · exact (ih h).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih h)

/-- The expansion of a product over pairs. -/
lemma prod_eq_sum_subsets (c : Pair → ℝ) (L : List Pair) :
    (L.map fun e ↦ 1 - C (c e) * (1 - X)).prod =
      ((subsets L).map fun S ↦ C ((-1) ^ S.length * (S.map c).prod) * (1 - X) ^ S.length).sum := by
  induction L with
  | nil => simp [subsets]
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons, ih, subsets, List.map_append, List.sum_append, sub_mul,
      one_mul, sub_eq_add_neg, List.map_map, ← neg_mul, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun S _ ↦ ?_
    simp only [Function.comp_apply, List.length_cons, List.map_cons, List.prod_cons, pow_succ,
      C_mul, C_neg, C_1]
    ring

/-- For values `0` and `1`, the product over pairs is a power of `t`. -/
lemma exists_prod_eq_pow (c : Pair → ℝ) (h : ∀ e, c e = 0 ∨ c e = 1) (L : List Pair) :
    ∃ m : ℕ, (m : ℝ) = (L.map c).sum ∧ (L.map fun e ↦ 1 - C (c e) * (1 - X)).prod = X ^ m := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons e L ih =>
    obtain ⟨m, h1, h2⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.prod_cons, h2, ← h1]
    rcases h e with h | h
    · exact ⟨m, by simp [h], by simp [h]⟩
    · exact ⟨m + 1, by simp [h, add_comm], by simp [h, pow_succ']⟩

/-- The sum over the pairs, for a symmetric function that is zero on the diagonal. -/
lemma two_mul_sum_edges (f : ℕ → ℕ → ℝ) (symm : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0)
    (n : ℕ) : 2 * ((edges n).map fun e ↦ f e.1 e.2).sum =
      ∑ i ∈ range n, ∑ j ∈ range n, f (2 * i) (2 * j) := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    have h : (((List.range' 0 n).map fun i ↦ (2 * i, 2 * n)).map fun e ↦ f e.1 e.2).sum =
        ∑ i ∈ range n, f (2 * i) (2 * n) := by
      rw [List.map_map, sum_map_range', sum_range]
      simp
    rw [edges, List.map_append, List.sum_append, mul_add, ih, h, sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, diag, symm (2 * n)]
    ring

lemma sum_map_sum {ι κ : Type*} (l : List ι) (s : Finset κ) (a : κ → ℝ) (b : κ → ι → ℝ) :
    (l.map fun i ↦ ∑ k ∈ s, a k * b k i).sum = ∑ k ∈ s, a k * (l.map (b k)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib]

lemma lhs_list_sum {ι : Type*} (n : ℕ) (l : List ι) (F : ι → ℝ[X]) (t : ℝ) :
    lhs n (l.map F).sum t = (l.map fun i ↦ lhs n (F i) t).sum := by
  induction l with
  | nil => simp [lhs]
  | cons i l ih => rw [List.map_cons, List.sum_cons, lhs_add, ih, List.map_cons, List.sum_cons]

variable {n : ℕ} {V : Type*} [Fintype V]

variable [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj] {w : Fin n → V → ℝ}
  (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1)

/-- The expansion for one draw. -/
lemma neg_lhs_pow (y : Place n → V) (t : ℝ) :
    -lhs n (X ^ conflicts G fun r ↦ y (0, r, 0)) t =
      ∑ k ∈ range ((edges n).length + 1), t ^ k * (1 - t) ^ ((edges n).length - k) *
        eval (.ofGraph G w0 w1) (goalPoly n (edges n).length k) y := by
  let c (e : Pair) : ℝ := conf G (y (place e.1)) (y (place e.2))
  obtain ⟨m, h1, h2⟩ := exists_prod_eq_pow c
    (fun e ↦ (RowSystem.ofGraph G w0 w1).c_eq _ _) (edges n)
  have hm : conflicts G (fun r ↦ y (0, r, 0)) = m := by
    have h := two_mul_sum_edges (fun p q ↦ conf G (y (place p)) (y (place q)))
      (fun _ _ ↦ (RowSystem.ofGraph G w0 w1).c_symm _ _) (fun _ ↦ by simp [conf]) n
    have hp (r : Fin n) : (place (2 * r) : Place n) = (0, r, 0) := by
      simpa [placeNum] using place_placeNum ((0, r, 0) : Place n)
    simp only [sum_range, hp] at h
    rw [← two_mul_conflicts G fun r ↦ y (0, r, 0)] at h
    have h3 : (conflicts G (fun r ↦ y (0, r, 0)) : ℝ) = m := by
      rw [h1]
      linarith
    exact_mod_cast h3
  have h3 (k : ℕ) : eval (.ofGraph G w0 w1) (goalPoly n (edges n).length k) y =
      ((subsets (edges n)).map fun S ↦
        (goalCoeff n (edges n).length k S.length : ℝ) * (S.map c).prod).sum := by
    simp only [eval, goalPoly, List.map_map]
    rfl
  simp only [h3]
  rw [hm, ← h2, prod_eq_sum_subsets, lhs_list_sum, ← sum_map_sum, ← neg_one_mul,
    ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun S hS ↦ ?_)
  have h4 := sum_goalCoeff n (length_le_of_mem_subsets hS) t
  simp only [← mul_assoc, ← sum_mul, ← h4, lhs_C_mul]
  ring

/-- **The left side of (D)** as a combination of the means of the polynomials `goalPoly`. -/
theorem neg_lhs_eq (t : ℝ) : n.factorial * -lhs n (genPoly G w) t =
    ∑ k ∈ range ((edges n).length + 1), t ^ k * (1 - t) ^ ((edges n).length - k) *
      RowSystem.mean (.ofGraph G w0 w1)
        (eval (.ofGraph G w0 w1) (goalPoly n (edges n).length k)) := by
  have h := RowSystem.mean_first (.ofGraph G w0 w1) (fun z ↦ -lhs n (X ^ conflicts G z) t)
    fun z π ↦ by rw [conflicts_comp]
  simp only [neg_lhs_pow G w0 w1, RowSystem.mean_sum, RowSystem.mean_mul_left] at h
  rw [h, genPoly, lhs_sum, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun z _ ↦ ?_)
  rw [lhs_C_mul, mul_neg]
  rfl

/-- **A certificate proves (D).** Here `N` is the number of pairs of rows. -/
theorem ineqD_of_certificate {N : ℕ} (hN : (edges n).length = N) {C : Certificate n}
    (hC : C.valid = true) (check : ∀ k ≤ N, C.check (goalPoly n N k) k = true) {w : Fin n → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) :
    IneqD n (genPoly G w) := by
  intro t h0 h1
  have h := neg_lhs_eq G w0 w1 t
  rw [hN] at h
  have h2 : 0 ≤ (n.factorial : ℝ) * -lhs n (genPoly G w) t := by
    rw [h]
    refine sum_nonneg fun k hk ↦ mul_nonneg ?_
      (C.mean_nonneg hC (check k (Nat.lt_succ_iff.mp (mem_range.mp hk))) _ half)
    exact mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.mpr h1.le) _)
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right h2 (by exact_mod_cast n.factorial_pos))

end ClearRows.Flow
