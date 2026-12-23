module

public import ClearSets.ManyClear.Growth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Few hits

* `few_hits`: in a conditioned system, few sets of clear rows contain a label of a given set of
  small weight. The proof removes one row and uses induction on the size of the sets.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ ν : I → V → ℝ} {G : SimpleGraph (I × V)}
  {R : Finset I} {M N : Set (I × V)} {j : ℕ}

lemma moment_nonneg (h : Law ν) (R : Finset I) (j : ℕ) : 0 ≤ moment ν G R j :=
  mean_nonneg h fun _ ↦ num_nonneg

omit [Fintype V] in
lemma num_erase_update (b : I) (x : I → V) (v : V) :
    num G (R.erase b) j (update x b v) = num G (R.erase b) j x :=
  dependsOn_num fun _ hk ↦ update_of_ne (ne_of_mem_erase (mem_coe.mp hk)) _ _

omit [Fintype V] in
lemma hits_erase_update (b : I) (x : I → V) (v : V) :
    hits G (R.erase b) M j (update x b v) = hits G (R.erase b) M j x := by
  have h1 {k : I} (hk : k ∈ R.erase b) : update x b v k = x k :=
    update_of_ne (ne_of_mem_erase hk) _ _
  have h2 : clear G (R.erase b) (update x b v) = clear G (R.erase b) x :=
    filter_congr fun i hi ↦ forall₂_congr fun k hk ↦ by rw [h1 hi, h1 hk]
  have h3 : clearOff G (R.erase b) M (update x b v) = clearOff G (R.erase b) M x := by
    rw [clearOff, h2]
    exact filter_congr fun i hi ↦ by rw [h1 (mem_clear.mp hi).1]
  rw [hits, hits, num_erase_update, h3]

lemma mean_hits_succ_le (h : Law ν) (R : Finset I) (M : Set (I × V)) (j : ℕ) :
    mean ν (hits G R M (j + 1)) ≤ ∑ b ∈ R, part ν M b * moment ν G (R.erase b) j := by
  refine (mean_mono h fun x _ ↦ hits_le).trans (le_of_eq ?_)
  rw [mean_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mean_row h b]
  simp only [update_self, num_erase_update, mean_mul_left, part, sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc, mul_ite, mul_one, mul_zero]
  rfl

/-- **A row is left out:** the upper bound. -/
lemma mean_num_update_le (h : Law ν) {l : I} (hl : l ∈ R) (v : V) :
    mean ν (fun x ↦ num G R (j + 1) (update x l v)) ≤
      moment ν G (R.erase l) (j + 1) + moment ν G (R.erase l) j := by
  rw [moment, moment, ← mean_add]
  refine mean_mono h fun x _ ↦ (num_le hl).trans ?_
  rw [num_erase_update, num_erase_update]

/-- **A row is left out:** the lower bound. -/
lemma le_mean_num_update (h : Law ν) {l : I} (hl : l ∈ R) (v : V) :
    moment ν G (R.erase l) j - mean ν (hits G (R.erase l) (nbr G (l, v)) j) ≤
      mean ν (fun x ↦ num G R j (update x l v)) := by
  rw [moment, ← mean_sub]
  refine mean_mono h fun x _ ↦ le_trans (le_of_eq ?_) (le_num hl)
  rw [update_self, num_erase_update, hits_erase_update]

lemma le_moment (h : Law ν) {l : I} (hl : l ∈ R) {η : ℝ}
    (hη : ∀ v, mean ν (hits G (R.erase l) (nbr G (l, v)) j) ≤ η * moment ν G (R.erase l) j) :
    (1 - η) * moment ν G (R.erase l) j ≤ moment ν G R j := by
  rw [moment, moment, mean_row h l (num G R j), ← moment]
  calc _ = ∑ v, ν l v * ((1 - η) * moment ν G (R.erase l) j) := by
        rw [← sum_mul, h.sum_one, one_mul]
    _ ≤ _ := sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (by
        linarith [hη v, le_mean_num_update (j := j) (G := G) h hl v]) (h.nonneg l v)

/-- If hits are rare, the moment changes little when a row is left out. -/
lemma moment_erase_le (h : Law ν) {b : I} (hb : b ∈ R) (hj : 1000 * (j + 1) ≤ #R)
    (hits_le : ∀ v, #(R.erase b) * mean ν (hits G (R.erase b) (nbr G (b, v)) j) ≤
      2.01 * j * moment ν G (R.erase b) j) :
    moment ν G (R.erase b) j ≤ 1.00202 * moment ν G R j := by
  have hR : (1000 : ℝ) * (j + 1) ≤ #R := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have m0 := moment_nonneg (G := G) h (R.erase b) j
  have hc : (#(R.erase b) : ℝ) = #R - 1 := by
    rw [← card_erase_add_one hb]
    push_cast
    ring
  have h2 := le_moment (j := j) (G := G) h hb (η := 0.00201) fun v ↦ by
    have h3 := hits_le v
    rw [hc] at h3
    have h4 := mul_le_mul_of_nonneg_right (by linarith : 1000 * (j : ℝ) ≤ #R - 1) m0
    have h5 : 0 < (#R : ℝ) - 1 := by linarith
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  linarith

/-- The step for the number of hits. -/
lemma few_hits_succ (h : System μ G) (hN : ∑ k, part μ N k ≤ 1 / 2) (hL : Law (cond μ N))
    (hj : 1000 * (j + 1) ≤ #R) (h1 : ∀ b ∈ R,
      moment (cond μ N) G (R.erase b) j ≤ 1.00202 * moment (cond μ N) G R j)
    {s : ℝ} (s0 : 0 ≤ s) (hM : ∑ b, part (cond μ N) M b ≤ s) :
    #R * mean (cond μ N) (hits G R M (j + 1)) ≤
      s * (2.01 * (j + 1 : ℕ) * moment (cond μ N) G R (j + 1)) := by
  have hR : (1000 : ℝ) * (j + 1) ≤ #R := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have m0 (j : ℕ) := moment_nonneg (G := G) hL R j
  have h2 : mean (cond μ N) (hits G R M (j + 1)) ≤ s * (1.00202 * moment (cond μ N) G R j) := by
    refine (mean_hits_succ_le hL R M j).trans ((sum_le_sum fun b hb ↦
      mul_le_mul_of_nonneg_left (h1 b hb) (part_nonneg hL M b)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ R) fun b _ _ ↦
      part_nonneg hL M b).trans hM) (mul_nonneg (by norm_num) (m0 j))
  have h3 := growth_cond h hN R j
  have h4 := mul_le_mul_of_nonneg_right (by linarith : 0.998 * (#R : ℝ) ≤ #R - 2 * j - 2) (m0 j)
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ j + 1) (m0 (j + 1))
  have h6 : #R * (1.00202 * moment (cond μ N) G R j) ≤
      2.01 * (j + 1 : ℕ) * moment (cond μ N) G R (j + 1) := by
    push_cast
    linarith
  calc _ ≤ #R * (s * (1.00202 * moment (cond μ N) G R j)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = s * (#R * (1.00202 * moment (cond μ N) G R j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 s0

/-- **Few hits.** -/
theorem few_hits (h : System μ G) (hN : ∑ k, part μ N k ≤ 1 / 2) (j : ℕ) (R : Finset I)
    (M : Set (I × V)) (hj : 1000 * j ≤ #R) (hM : ∑ k, part μ M k ≤ 1 / 2) :
    #R * mean (cond μ N) (hits G R M j) ≤ 2.01 * j * moment (cond μ N) G R j := by
  have half (k : I) : part μ N k ≤ 1 / 2 :=
    (single_le_sum (fun k _ ↦ part_nonneg h.law N k) (mem_univ k)).trans hN
  have hL := cond_law h.law fun k ↦ (half k).trans_lt (by norm_num)
  induction j generalizing R M with
  | zero =>
    have : hits G R M 0 = fun _ ↦ 0 := funext fun x ↦ by simp [hits, num]
    rw [this, mean_const hL]
    simp
  | succ j ih =>
    refine (few_hits_succ (s := 1) h hN hL hj (fun b hb ↦ moment_erase_le hL hb hj fun v ↦
      ih (R.erase b) (nbr G (b, v)) (by have := card_erase_add_one hb; omega)
        (h.sum_part (b, v))) zero_le_one ?_).trans_eq (one_mul _)
    calc ∑ b, part (cond μ N) M b ≤ ∑ b, 2 * part μ M b := sum_le_sum fun b _ ↦ by
          rw [part, part, mul_sum]
          refine sum_le_sum fun v _ ↦ ?_
          split_ifs
          · exact cond_le h.law half b v
          · simp
      _ ≤ 1 := by
          rw [← mul_sum]
          linarith

/-- Without a condition there are half as many hits. -/
theorem few_hits_univ (h : System μ G) (j : ℕ) (R : Finset I)
    (M : Set (I × V)) (hj : 1000 * j ≤ #R) (hM : ∑ k, part μ M k ≤ 1 / 2) :
    #R * mean μ (hits G R M j) ≤ 1.005 * j * moment μ G R j := by
  have h0 : ∑ k, part μ (∅ : Set (I × V)) k ≤ 1 / 2 := by simp [part]
  have hL : Law (cond μ (∅ : Set (I × V))) := by
    rw [cond_empty]
    exact h.law
  cases j with
  | zero =>
    have : hits G R M 0 = fun _ ↦ 0 := funext fun x ↦ by simp [hits, num]
    rw [this, mean_const h.law]
    simp
  | succ j =>
    have h1 := few_hits_succ (N := ∅) (M := M) (s := 1 / 2) h h0 hL hj
      (fun b hb ↦ moment_erase_le hL hb hj fun v ↦
        few_hits h h0 j (R.erase b) (nbr G (b, v)) (by have := card_erase_add_one hb; omega)
          (h.sum_part (b, v))) (by norm_num) (by rwa [cond_empty])
    rw [cond_empty] at h1
    linarith

end ClearSets
