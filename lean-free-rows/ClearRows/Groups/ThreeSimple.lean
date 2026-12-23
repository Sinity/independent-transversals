module

public import ClearRows.Groups.Columns
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At most three simple rows

* `le_value_fix`: the bound `1 / 4 ^ N` for `N ≤ 2` simple rows, if the label of one arbitrary row
  is fixed.
* `le_value_of_card_le`: the bound `2 / 4 ^ N` for `1 ≤ N ≤ 3` simple rows.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset Function

/-- The largest sum of products for numbers in `[0, 1 / 2]` with given bounds for the sums. -/
lemma sum_mul_le {K : Type*} [Fintype K] [DecidableEq K] {a b : K → ℝ} {c d : ℝ}
    (a0 : ∀ k, 0 ≤ a k) (a1 : ∀ k, a k ≤ 1 / 2) (b0 : ∀ k, 0 ≤ b k) (b1 : ∀ k, b k ≤ 1 / 2)
    (ha : ∑ k, a k ≤ c) (hb : ∑ k, b k ≤ d) (hc : 1 / 2 ≤ c) (hd : 1 / 2 ≤ d) (hd1 : d ≤ 1) :
    ∑ k, a k * b k ≤ c * d - (c + d) / 2 + 1 / 2 := by
  -- The two largest numbers `a k` are `x` and `y`.
  obtain ⟨x, y, x1, y0, yx, hxy, h⟩ : ∃ x y : ℝ, x ≤ 1 / 2 ∧ 0 ≤ y ∧ y ≤ x ∧ x + y ≤ c ∧
      ∑ k, a k * b k ≤ y * d + (x - y) / 2 := by
    rcases isEmpty_or_nonempty K with hK | hK
    · exact ⟨0, 0, by norm_num, le_rfl, le_rfl, by linarith, by simp⟩
    obtain ⟨k, -, hk⟩ := exists_max_image univ a univ_nonempty
    obtain ⟨y, y0, yk, hy, hky⟩ : ∃ y, 0 ≤ y ∧ y ≤ a k ∧ (∀ l ∈ univ.erase k, a l ≤ y) ∧
        a k + y ≤ c := by
      rcases (univ.erase k).eq_empty_or_nonempty with h | h
      · refine ⟨0, le_rfl, a0 k, by simp [h], ?_⟩
        linarith [a1 k]
      · obtain ⟨l, hl, hl'⟩ := exists_max_image _ a h
        refine ⟨a l, a0 l, hk l (mem_univ l), hl', le_trans ?_ ha⟩
        rw [← add_sum_erase _ _ (mem_univ k)]
        exact add_le_add_right (single_le_sum (fun l _ ↦ a0 l) hl) _
    refine ⟨a k, y, a1 k, y0, yk, hky, ?_⟩
    have h1 : ∑ l ∈ univ.erase k, a l * b l ≤ y * ∑ l ∈ univ.erase k, b l := by
      rw [mul_sum]
      exact sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right (hy l hl) (b0 l)
    rw [← add_sum_erase _ _ (mem_univ k)] at hb ⊢
    have h2 := mul_le_mul_of_nonneg_left hb y0
    have h3 := mul_le_mul_of_nonneg_left (b1 k) (sub_nonneg.mpr yk)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_left x1 (sub_nonneg.mpr hd1)
  linarith

variable {J K V : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype V]
  {Q : K → V → ℝ} {p : K → J → V → ℝ} {w : K → J → ℝ}

/-- The numbers if the label of the arbitrary row `k` is `v`. -/
def fix (p : K → J → V → ℝ) (k : K) (v : V) : K → J → V → ℝ :=
  update p k fun j _ ↦ p k j v

omit [Fintype J] [DecidableEq J] [Fintype V] in
lemma free_fix (k : K) (v : V) (j : J) (y : K → V) :
    free (fix p k v) j y = free p j (update y k v) := by
  unfold free fix
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [hl]

/-- The bound for at most two simple rows, if the row `k` has the label `v`. -/
lemma le_value_fix (h : Columns Q p w) (k : K) (v : V) {s : Finset J} (hs : #s ≤ 2) :
    1 / 4 ^ #s ≤ value Q (fix p k v) s := by
  have Q1 := h.sum_prob
  let c (j : J) : ℝ := 1 - p k j v
  have c0 (j : J) : 1 / 2 ≤ c j := by linarith [h.le_half k j v]
  have c1 (j : J) : c j ≤ 1 := by linarith [h.nonneg k j v]
  have weight (j : J) : ∑ l ∈ univ.erase k, w l j ≤ c j := by
    have := h.sum_weight j
    rw [← add_sum_erase _ _ (mem_univ k)] at this
    linarith [h.le_weight k j v]
  have rest_ge (j : J) : c j / 2 ≤ rest Q (fix p k v) j := by
    have h1 : avg Q (fix p k v) k j = p k j v := by simp [avg, fix, ← sum_mul, Q1]
    have h2 : ∑ l ∈ univ.erase k, avg Q (fix p k v) l j ≤ ∑ l ∈ univ.erase k, w l j / 2 :=
      sum_le_sum fun l hl ↦ by
        simpa only [avg, fix, update_of_ne (ne_of_mem_erase hl)] using h.avg_le l j
    rw [← sum_div] at h2
    rw [rest, ← add_sum_erase _ _ (mem_univ k), h1]
    linarith [weight j]
  have one (j : J) : value Q (fix p k v) {j} = rest Q (fix p k v) j := by
    have := mean_prod_insert (p := fix p k v) Q1 (notMem_empty j) (by simp)
    simpa [value_empty Q1] using this
  obtain hs | hs | hs : #s = 0 ∨ #s = 1 ∨ #s = 2 := by omega
  · rw [card_eq_zero.mp hs, value_empty Q1]
    simp
  · obtain ⟨j, rfl⟩ := card_eq_one.mp hs
    rw [one, card_singleton]
    linarith [rest_ge j, c0 j]
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hs
  rw [hs, mean_prod_insert Q1 (by simpa using hij) fun l i hi j hj hij ↦
    absurd ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm) hij, one, sum_singleton,
    erase_singleton, value_empty Q1, mul_one]
  let m (j : J) (l : K) : ℝ := if l = k then 0 else min (w l j) (1 / 2)
  have m0 (j : J) (l : K) : 0 ≤ m j l := by
    simp only [m]
    split_ifs
    exacts [le_rfl, le_min (h.weight_nonneg l j) (by norm_num)]
  have m1 (j : J) (l : K) : m j l ≤ 1 / 2 := by
    simp only [m]
    split_ifs
    exacts [by norm_num, min_le_right _ _]
  have m2 (j : J) : ∑ l, m j l ≤ c j := by
    rw [← add_sum_erase _ _ (mem_univ k), show m j k = 0 by simp [m], zero_add]
    refine le_trans (sum_le_sum fun l hl ↦ ?_) (weight j)
    simp only [m, ite_eq_right (ne_of_mem_erase hl)]
    exact min_le_left _ _
  have h1 : -(4 * ∑ l, cov Q (fix p k v) l i j) ≤ ∑ l, m i l * m j l := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    rcases eq_or_ne l k with rfl | hl
    · simp [m, cov, avg, fix, ← sum_mul, Q1]
    · simpa only [m, cov, avg, fix, update_of_ne hl, ite_eq_right hl] using h.neg_cov_le l i j
  have h2 := sum_mul_le (m0 i) (m1 i) (m0 j) (m1 j) (m2 i) (m2 j) (c0 i) (c0 j) (c1 j)
  have h3 := mul_le_mul (rest_ge i) (rest_ge j) (by linarith [c0 j]) (by linarith [c0 i, rest_ge i])
  have h4 : p k i v + p k j v ≤ 1 / 2 := by
    refine le_trans ?_ (h.half k v)
    rw [← sum_pair (f := fun l ↦ p k l v) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ h.nonneg k l v
  have e : c i + c j = 2 - (p k i v + p k j v) := by simp only [c]; ring
  linarith

/-- **At most three simple rows.** -/
theorem Columns.le_value_of_card_le [Nonempty J] (h : Columns Q p w) (hJ : Fintype.card J ≤ 3) :
    2 / 4 ^ Fintype.card J ≤ value Q p univ := by
  have Q1 := h.sum_prob
  obtain ⟨i⟩ := ‹Nonempty J›
  let t : Finset J := univ.erase i
  have ht : #t + 1 = Fintype.card J := card_erase_add_one (mem_univ i)
  let F (y : K → V) : ℝ := ∏ j ∈ t, free p j y
  have fixed (k : K) (v : V) : 1 / 4 ^ #t ≤ mean Q fun y ↦ F (update y k v) := by
    simpa only [value, free_fix] using le_value_fix h k v (s := t) (by omega)
  have mul (k : K) {g : V → ℝ} (g0 : ∀ v, 0 ≤ g v) :
      (∑ v, Q k v * g v) * (1 / 4 ^ #t) ≤ mean Q fun y ↦ g (y k) * F y := by
    rw [mean_update Q1 k]
    simp only [update_self, mean_sum]
    rw [sum_mul]
    refine sum_le_sum fun v _ ↦ ?_
    have e : (mean Q fun y ↦ Q k v * (g v * F (update y k v))) =
        Q k v * g v * mean Q fun y ↦ F (update y k v) := by
      simp only [mean, mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (fixed k v) (mul_nonneg (h.prob_nonneg k v) (g0 v))
  have whole : 1 / 4 ^ #t ≤ mean Q F := by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
    · have : F = fun _ ↦ 1 := funext fun y ↦ by simp [F, free]
      rw [this, mean_const Q1, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · simpa [Q1] using mul k (g := fun _ ↦ 1) fun _ ↦ zero_le_one
  have e (y : K → V) : ∏ j, free p j y =
      (∑ k, (w k i - p k i (y k)) * F y) - -(1 - ∑ k, w k i) * F y := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← sum_mul, sum_sub_distrib, free]
    ring
  have e2 : (mean Q fun y ↦ -(1 - ∑ k, w k i) * F y) = -(1 - ∑ k, w k i) * mean Q F := by
    simp only [mean, mul_sum, mul_left_comm]
  rw [value]
  simp only [e, mean_sub, mean_sum, e2]
  have h1 := sum_le_sum fun k (_ : k ∈ univ) ↦
    mul k (g := fun v ↦ w k i - p k i v) fun v ↦ sub_nonneg.mpr (h.le_weight k i v)
  have h2 := mul_le_mul_of_nonneg_left whole (sub_nonneg.mpr (h.sum_weight i))
  have e3 (k : K) : ∑ v, Q k v * (w k i - p k i v) = w k i - avg Q p k i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Q1, one_mul, avg]
  simp only [e3, ← sum_mul, sum_sub_distrib] at h1
  have h3 := mul_le_mul_of_nonneg_right (h.half_le_rest i) (by positivity : 0 ≤ 1 / (4 : ℝ) ^ #t)
  rw [rest] at h3
  have e4 : (2 : ℝ) / 4 ^ Fintype.card J = 1 / 2 * (1 / 4 ^ #t) := by
    rw [← ht, pow_succ]
    field_simp
    norm_num
  rw [e4]
  linarith

end ClearRows.Groups
