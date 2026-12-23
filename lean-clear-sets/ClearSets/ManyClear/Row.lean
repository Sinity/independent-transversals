module

public import ClearSets.ManyClear.Hits
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One row has little influence

* `Small`: the bounds for the moments of a conditioned system that are used here.
* `moment_cond_le`: a condition of small weight changes the moments little.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ ν ν' : I → V → ℝ} {G : SimpleGraph (I × V)}
  {R : Finset I} {N : Set (I × V)} {j : ℕ} {η : ℝ}

/-- Sets of `j` clear rows seldom contain a label in conflict with a given one, and the mean number
of sets of `j - 1` clear rows is small in comparison. -/
structure Small (ν : I → V → ℝ) (G : SimpleGraph (I × V)) (R : Finset I) (j : ℕ) (η : ℝ) :
    Prop where
  hits_le : ∀ p, mean ν (hits G R (nbr G p) j) ≤ η * moment ν G R j
  pred_le : ∀ i, j = i + 1 → moment ν G R i ≤ η * moment ν G R j

/-- The mean for a given label of the row `l`. -/
lemma mean_num_update_le' (h : Law ν) {l : I} (hl : l ∈ R) (hη : 0 ≤ η)
    (hS : Small ν G (R.erase l) j η) (v : V) :
    mean ν (fun x ↦ num G R j (update x l v)) ≤ (1 + η) * moment ν G (R.erase l) j := by
  cases j with
  | zero =>
    have e (R : Finset I) : num G R 0 = fun _ ↦ 1 := funext fun x ↦ by simp [num]
    simp only [moment, e, mean_const h]
    linarith
  | succ j =>
    have := mean_num_update_le (j := j) (G := G) h hl v
    linarith [hS.pred_le j rfl]

lemma moment_le (h : Law ν) {l : I} (hl : l ∈ R) (hS : Small ν G (R.erase l) j η) :
    (1 - η) * moment ν G (R.erase l) j ≤ moment ν G R j :=
  le_moment h hl fun v ↦ hS.hits_le (l, v)

/-- The law of a row does not matter for a function that does not depend on this row. -/
lemma mean_congr_law (h : Law ν) (h' : Law ν') {l : I} (e : ∀ k ≠ l, ν k = ν' k)
    {f : (I → V) → ℝ} (hf : ∀ x v, f (update x l v) = f x) : mean ν f = mean ν' f := by
  have h1 {κ κ' : I → V → ℝ} (hκ' : Law κ') : mean κ f =
      ∑ p : (I → V) × V, (∏ k ∈ univ.erase l, κ k (p.1 k)) * κ l (p.1 l) * κ' l p.2 * f p.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, hκ'.sum_one, mul_one, mul_comm _ (κ l (x l)),
      mul_prod_erase univ (fun k ↦ κ k (x k)) (mem_univ l)]
  have inv : Involutive fun p : (I → V) × V ↦ (update p.1 l p.2, p.1 l) := fun p ↦ by simp
  rw [h1 h', h1 h, ← Equiv.sum_comp (inv.toPerm _)]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Involutive.coe_toPerm, update_self, hf]
  rw [prod_congr rfl fun k hk ↦ show ν k (update p.1 l p.2 k) = ν' k (p.1 k) by
    rw [update_of_ne (ne_of_mem_erase hk), e k (ne_of_mem_erase hk)]]
  ring

/-- **The law of one row is changed.** -/
lemma moment_change (h : Law ν) (h' : Law ν') {l : I} (hl : l ∈ R) (hη : 0 ≤ η)
    (hS : Small ν' G (R.erase l) j η) (e : ∀ k ≠ l, ν k = ν' k) {d : ℝ}
    (hd : ∑ v, max (ν l v - ν' l v) 0 ≤ d) :
    moment ν G R j ≤ moment ν' G R j + 2 * η * d * moment ν' G (R.erase l) j := by
  set m := moment ν' G (R.erase l) j
  have m0 : 0 ≤ m := moment_nonneg h' (R.erase l) j
  let f (v : V) : ℝ := mean ν' fun x ↦ num G R j (update x l v)
  -- The mean for a given label of the row `l` does not depend on the law of this row.
  have h1 (v : V) : mean ν (fun x ↦ num G R j (update x l v)) = f v :=
    mean_congr_law h h' e fun x u ↦ by rw [update_idem]
  have h2 (v : V) : f v ≤ (1 + η) * m := mean_num_update_le' h' hl hη hS v
  have h3 (v : V) : (1 - η) * m ≤ f v := by
    linarith [hS.hits_le (l, v), le_mean_num_update (j := j) (G := G) h' hl v]
  have h4 : moment ν G R j - moment ν' G R j =
      ∑ v, (ν l v - ν' l v) * (f v - (1 - η) * m) := by
    have h5 : ∑ v, (ν l v - ν' l v) * ((1 - η) * m) = 0 := by
      rw [← sum_mul, sum_sub_distrib, h.sum_one, h'.sum_one, sub_self, zero_mul]
    simp only [mul_sub _ (f _)]
    rw [sum_sub_distrib, h5, sub_zero, moment, moment, mean_row h l, mean_row h' l]
    simp only [h1, sub_mul, sum_sub_distrib, f]
  have h6 : ∑ v, (ν l v - ν' l v) * (f v - (1 - η) * m) ≤
      ∑ v, max (ν l v - ν' l v) 0 * (2 * η * m) := by
    refine sum_le_sum fun v _ ↦ ?_
    have h7 := sub_nonneg.mpr (h3 v)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) h7).trans
      (mul_le_mul_of_nonneg_left (by linarith [h2 v]) (le_max_right _ _))
  rw [← sum_mul] at h6
  have h8 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2 * η * m)
  linarith

/-- The labels of a set in the rows `Q`. -/
def within (N : Set (I × V)) (Q : Finset I) : Set (I × V) := {p | p.1 ∈ Q ∧ p ∈ N}

omit [Fintype I] in
lemma part_within (Q : Finset I) (k : I) :
    part μ (within N Q) k = if k ∈ Q then part μ N k else 0 := by
  by_cases hk : k ∈ Q
  · rw [ite_eq_left hk]
    exact sum_congr rfl fun v _ ↦ if_congr (and_iff_right hk) rfl rfl
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ hk h.1

omit [Fintype I] in
lemma cond_within (Q : Finset I) (k : I) :
    cond μ (within N Q) k = if k ∈ Q then cond μ N k else μ k := by
  ext v
  by_cases hk : k ∈ Q
  · rw [ite_eq_left hk, cond, cond, part_within, ite_eq_left hk]
    exact if_congr (and_iff_right hk) rfl rfl
  · rw [ite_eq_right hk, cond, part_within, ite_eq_right hk, sub_zero, div_one]
    exact ite_eq_right fun h ↦ hk h.1

omit [Fintype I] in
/-- The distance of a law and the conditioned law. -/
lemma sum_max_cond (h : Law μ) (hN : ∀ k, part μ N k < 1) (k : I) :
    ∑ v, max (cond μ N k v - μ k v) 0 = part μ N k := by
  have e (v : V) : max (cond μ N k v - μ k v) 0 =
      cond μ N k v - if (k, v) ∈ N then 0 else μ k v := by
    rw [cond]
    split_ifs
    · rw [zero_sub, sub_zero, max_eq_right (neg_nonpos.mpr (h.nonneg k v))]
    · exact max_eq_left (sub_nonneg.mpr (le_div_self (h.nonneg k v) (sub_pos.mpr (hN k))
        (sub_le_self _ (part_nonneg h N k))))
  simp only [e]
  rw [sum_sub_distrib, (cond_law h hN).sum_one, ← one_sub_part h]
  ring

/-- **A condition of small weight** raises the moments by a small factor only. -/
theorem moment_cond_le (h : Law μ) (hN : ∀ k, part μ N k < 1) (hη : 0 ≤ η) (hη' : η < 1)
    (hS : ∀ Q ⊆ R, ∀ l ∈ R, Small (cond μ (within N Q)) G (R.erase l) j η) {Q : Finset I}
    (hQ : Q ⊆ R) (small : 2 * η / (1 - η) * ∑ k ∈ Q, part μ N k ≤ 1) :
    (1 - 2 * η / (1 - η) * ∑ k ∈ Q, part μ N k) * moment (cond μ (within N Q)) G R j ≤
      moment μ G R j := by
  have hW (Q : Finset I) : Law (cond μ (within N Q)) := cond_law h fun k ↦ by
    rw [part_within]
    split_ifs
    exacts [hN k, one_pos]
  set κ := 2 * η / (1 - η) with hκ
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  induction Q using Finset.induction_on with
  | empty =>
    have : within N ∅ = ∅ := by
      ext p
      simp [within]
    rw [sum_empty, mul_zero, sub_zero, one_mul, this, cond_empty]
  | insert l Q hl ih =>
    have hlR := hQ (mem_insert_self l Q)
    have hQ' := (subset_insert l Q).trans hQ
    have p0 := part_nonneg h N l
    have s0 : 0 ≤ ∑ k ∈ Q, part μ N k := sum_nonneg fun k _ ↦ part_nonneg h N k
    rw [sum_insert hl] at small ⊢
    have small' : κ * ∑ k ∈ Q, part μ N k ≤ 1 := by nlinarith
    have h1 := ih hQ' small'
    have h2 := moment_change (R := R) (d := part μ N l) (hW (insert l Q)) (hW Q) hlR hη
      (hS Q hQ' l hlR) (fun k hk ↦ by simp [cond_within, hk]) (le_of_eq (by
        rw [cond_within, cond_within, ite_eq_left (mem_insert_self l Q), ite_eq_right hl]
        exact sum_max_cond h hN l))
    -- The system without the row `l` is compared with the new one.
    have h3 : (1 - η) * moment (cond μ (within N Q)) G (R.erase l) j ≤
        moment (cond μ (within N (insert l Q))) G R j := by
      have h4 {f : (I → V) → ℝ} (hf : ∀ x v, f (update x l v) = f x) :
          mean (cond μ (within N (insert l Q))) f = mean (cond μ (within N Q)) f :=
        mean_congr_law (hW _) (hW _) (fun k hk ↦ by simp [cond_within, hk]) hf
      have h5 := le_moment (j := j) (G := G) (η := η) (hW (insert l Q)) hlR fun v ↦ by
        rw [moment, h4 fun x u ↦ hits_erase_update l x u, h4 fun x u ↦ num_erase_update l x u]
        exact (hS Q hQ' l hlR).hits_le (l, v)
      rwa [moment, h4 fun x u ↦ num_erase_update l x u] at h5
    set a := moment (cond μ (within N Q)) G R j
    set c := moment (cond μ (within N (insert l Q))) G R j
    have c0 : 0 ≤ c := moment_nonneg (hW _) R j
    have h6 : (1 - κ * part μ N l) * c ≤ a := by
      have h7 : 2 * η * part μ N l * moment (cond μ (within N Q)) G (R.erase l) j ≤
          κ * part μ N l * c := by
        have h8 : 2 * η = κ * (1 - η) := by
          rw [hκ, div_mul_cancel₀ _ (by linarith)]
        rw [h8]
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg κ0 p0)
        linarith
      linarith
    have h9 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr small')
    have h10 := mul_nonneg (mul_nonneg (mul_nonneg κ0 p0) (mul_nonneg κ0 s0)) c0
    linarith

end ClearSets
