module

public import ClearRows.Links.Heavy
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rows of labels with conflicts in one other row

A row `i` is a probability distribution `P i` on the labels, and the conflicts are the edges of a
graph. If every label has conflicts with one other row only, then the mean of `w ^ k`, where `k` is
the number of rows without a conflict, is the polynomial `mu` for the probabilities of a conflict
between two rows.

* `mean_eq_mu`: this formula.
* `system`: these probabilities satisfy the conditions of the bound for `mu`.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial Function

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- The mean over all choices of one label from each row. -/
noncomputable def mean (P : I → V → ℝ) (f : (I → V) → ℝ[X]) : ℝ[X] :=
  ∑ x : I → V, C (∏ i, P i (x i)) * f x

variable {P : I → V → ℝ}

/-- The label of row `i` may be drawn again. -/
lemma mean_update (h1 : ∀ i, ∑ u, P i u = 1) (i : I) (f : (I → V) → ℝ[X]) :
    mean P f = mean P fun x ↦ ∑ u, C (P i u) * f (update x i u) := by
  have swap (x : I → V) (u : V) :
      (∏ j, P j (update x i u j)) * P i (x i) = (∏ j, P j (x j)) * P i u := by
    have h : ∏ j ∈ univ.erase i, P j (update x i u j) = ∏ j ∈ univ.erase i, P j (x j) :=
      prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), h, update_self]
    ring
  have h2 : mean P f = ∑ p : (I → V) × V, C ((∏ j, P j (p.1 j)) * P i p.2) * f p.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← map_sum, ← mul_sum, h1, mul_one]
  have h3 : (mean P fun x ↦ ∑ u, C (P i u) * f (update x i u)) =
      ∑ p : (I → V) × V, C ((∏ j, P j (p.1 j)) * P i p.2) * f (update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [mul_sum]
    exact sum_congr rfl fun u _ ↦ by rw [C_mul, mul_assoc]
  have inv : Involutive fun p : (I → V) × V ↦ (update p.1 i p.2, p.1 i) := fun p ↦ by simp
  rw [h2, h3, ← Equiv.sum_comp (inv.toPerm _)]
  exact sum_congr rfl fun p _ ↦ by simp [swap]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One if the labels are in conflict, and zero otherwise. -/
def conf (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The conflict mass of the label `u` in the row `j`. -/
def mass (P : I → V → ℝ) (j : I) (u : V) : ℝ := ∑ v, P j v * conf G u v

/-- The probability of a conflict between two rows. -/
def link (P : I → V → ℝ) (i j : I) : ℝ := ∑ u, P i u * mass G P j u

/-- The number of rows in `s` without a conflict with a row in `s`. -/
def free (s : Finset I) (x : I → V) : ℕ := #{i ∈ s | ∀ j ∈ s, ¬ G.Adj (x i) (x j)}

/-- Every label has conflicts with one other row only. Labels without weight do not count. -/
def OneRow (P : I → V → ℝ) : Prop := ∀ i j k u v v', i ≠ j → i ≠ k → P i u ≠ 0 → P j v ≠ 0 →
  P k v' ≠ 0 → G.Adj u v → G.Adj u v' → j = k

variable {G}

omit [Fintype V] in
lemma conf_symm (u v : V) : conf G u v = conf G v u := by simp [conf, G.adj_comm]

omit [Fintype I] [DecidableEq I] in
lemma link_symm (i j : I) : link G P i j = link G P j i := by
  simp only [link, mass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
  rw [conf_symm u v]
  ring

/-- A conflict between two rows is independent of the other rows. -/
lemma mean_conf_mul (h1 : ∀ i, ∑ u, P i u = 1) {i j : I} (h : i ≠ j) {f : (I → V) → ℝ[X]}
    (hi : ∀ x u, f (update x i u) = f x) (hj : ∀ x u, f (update x j u) = f x) :
    mean P (fun x ↦ C (conf G (x i) (x j)) * f x) = C (link G P i j) * mean P f := by
  rw [mean_update h1 i, mean_update h1 j]
  simp only [update_self, update_of_ne h.symm, hi, hj]
  have e : C (link G P i j) =
      ∑ v, C (P j v) * ∑ u, C (P i u) * C (conf G u v) := by
    rw [link_symm]
    simp only [link, mass, map_sum, C_mul, conf_symm]
  rw [e, mean, mean, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [← mul_assoc, ← sum_mul]
  ring

omit [Fintype V] in
/-- One row is removed from the count of the rows without a conflict. -/
lemma pow_free_eq (one : OneRow G P) {x : I → V} (hx : ∀ i, P i (x i) ≠ 0) {s : Finset I} {i : I}
    (hi : i ∈ s) : w ^ free G s x = w * w ^ free G (s.erase i) x -
      2 * u * ∑ j ∈ s.erase i, C (conf G (x i) (x j)) * w ^ free G ((s.erase i).erase j) x := by
  have uniq {i j k : I} (h1 : G.Adj (x i) (x j)) (h2 : G.Adj (x i) (x k)) : j = k :=
    one i j k _ _ _ (fun h ↦ G.loopless.irrefl _ (h ▸ h1)) (fun h ↦ G.loopless.irrefl _ (h ▸ h2))
      (hx i) (hx j) (hx k) h1 h2
  by_cases h : ∃ j ∈ s, G.Adj (x i) (x j)
  · obtain ⟨j, hj, hij⟩ := h
    have hne : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hij)
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
    have e1 : free G s x = free G ((s.erase i).erase j) x := by
      unfold free
      congr 1
      ext k
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hk, h⟩
        exact ⟨⟨fun e ↦ h i hi (e ▸ hij.symm), fun e ↦ h j hj (e ▸ hij), hk⟩,
          fun l hl ↦ h l hl.2.2⟩
      · rintro ⟨⟨hkj, hki, hk⟩, h⟩
        refine ⟨hk, fun l hl hkl ↦ ?_⟩
        by_cases h1 : l = i
        · exact hkj (uniq (h1 ▸ hkl.symm) hij)
        by_cases h2 : l = j
        · exact hki (uniq (h2 ▸ hkl.symm) hij.symm)
        · exact h l ⟨h2, h1, hl⟩ hkl
    have e2 : free G (s.erase i) x = free G ((s.erase i).erase j) x + 1 := by
      unfold free
      rw [← card_insert_of_notMem (a := j) (by simp)]
      congr 1
      ext k
      simp only [mem_filter, mem_erase, mem_insert]
      constructor
      · rintro ⟨⟨hki, hk⟩, h⟩
        exact or_iff_not_imp_left.mpr fun hkj ↦ ⟨⟨hkj, hki, hk⟩, fun l hl ↦ h l hl.2⟩
      · rintro (rfl | ⟨⟨hkj, hki, hk⟩, h⟩)
        · exact ⟨⟨hne.symm, hj⟩, fun l hl h ↦ hl.1 (uniq h hij.symm)⟩
        · refine ⟨⟨hki, hk⟩, fun l hl hkl ↦ ?_⟩
          by_cases h2 : l = j
          · exact hki (uniq (h2 ▸ hkl.symm) hij.symm)
          · exact h l ⟨h2, hl⟩ hkl
    rw [sum_eq_single j (fun k _ hk ↦ by
        rw [conf, ite_eq_right fun h ↦ hk (uniq h hij), C_0, zero_mul]) fun h ↦ absurd hj' h,
      conf, ite_eq_left hij, C_1, e1, e2, two_mul_u, pow_succ]
    ring
  · push Not at h
    have e : free G s x = free G (s.erase i) x + 1 := by
      unfold free
      rw [← card_insert_of_notMem (a := i) (by simp)]
      congr 1
      ext k
      simp only [mem_filter, mem_erase, mem_insert]
      constructor
      · rintro ⟨hk, h'⟩
        exact or_iff_not_imp_left.mpr fun hki ↦ ⟨⟨hki, hk⟩, fun l hl ↦ h' l hl.2⟩
      · rintro (rfl | ⟨⟨hki, hk⟩, h'⟩)
        · exact ⟨hi, h⟩
        · refine ⟨hk, fun l hl hkl ↦ ?_⟩
          by_cases h1 : l = i
          · exact h k hk (h1 ▸ hkl.symm)
          · exact h' l ⟨h1, hl⟩ hkl
    rw [sum_eq_zero fun j hj ↦ by
      rw [conf, ite_eq_right (h j (mem_of_mem_erase hj)), C_0, zero_mul], e, pow_succ]
    ring

/-- **The mean is the matching polynomial.** -/
theorem mean_eq_mu (h1 : ∀ i, ∑ u, P i u = 1) (one : OneRow G P) (s : Finset I) :
    mean P (fun x ↦ w ^ free G s x) = mu (link G P) s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have h := prod_univ_sum (fun _ : I ↦ (univ : Finset V)) P
      simp only [h1, prod_const_one, Fintype.piFinset_univ] at h
      rw [mu_empty, ← C_1, h, map_sum]
      simp [mean, free]
    have lt := card_erase_lt_of_mem hi
    have e : mean P (fun x ↦ w ^ free G s x) = w * mean P (fun x ↦ w ^ free G (s.erase i) x) -
        2 * u * ∑ j ∈ s.erase i, mean P (fun x ↦
          C (conf G (x i) (x j)) * w ^ free G ((s.erase i).erase j) x) := by
      simp only [mean]
      rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : ∏ i, P i (x i) = 0
      · simp [hx]
      · rw [pow_free_eq one (fun i ↦ prod_ne_zero_iff.mp hx i (mem_univ i)) hi, ← mul_sum]
        ring
    rw [e, mu_eq link_symm hi, expand, ih _ lt _ rfl]
    refine congrArg _ (congrArg _ (sum_congr rfl fun j hj ↦ ?_))
    have same {t : Finset I} {k : I} (hk : k ∉ t) (x : I → V) (v : V) :
        free G t (update x k v) = free G t x := by
      unfold free
      congr 1
      refine filter_congr fun l hl ↦ forall₂_congr fun m hm ↦ ?_
      rw [update_of_ne (ne_of_mem_of_not_mem hl hk), update_of_ne (ne_of_mem_of_not_mem hm hk)]
    rw [mean_conf_mul h1 (ne_of_mem_erase hj).symm
        (fun x v ↦ by rw [same fun h ↦ notMem_erase i s (mem_of_mem_erase h)])
        (fun x v ↦ by rw [same (notMem_erase j _)]),
      ih _ (card_erase_le.trans_lt lt) _ rfl]

/-- The weight of the labels of row `i` that have conflicts with row `j`. -/
noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ) (i j : I) : ℝ :=
  ∑ u, P i u * if ∃ v, P j v ≠ 0 ∧ G.Adj u v then 1 else 0

/-- The probabilities of conflicts and the weights are a system. -/
lemma system (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1) (one : OneRow G P)
    (half : ∀ i u, P i u ≠ 0 → ∑ j ∈ univ.erase i, mass G P j u ≤ 1 / 2) :
    System (link G P) (weight G P) univ := by
  have c0 (u v : V) : 0 ≤ conf G u v := by unfold conf; split_ifs <;> norm_num
  have m0 (j : I) (u : V) : 0 ≤ mass G P j u := sum_nonneg fun v _ ↦ mul_nonneg (h0 j v) (c0 u v)
  have ind (c : Prop) [Decidable c] : (0 : ℝ) ≤ if c then 1 else 0 := by split_ifs <;> norm_num
  refine ⟨link_symm, fun i _ j _ _ ↦ sum_nonneg fun u _ ↦ mul_nonneg (h0 i u) (m0 j u),
    fun i _ j _ _ ↦ sum_nonneg fun u _ ↦ mul_nonneg (h0 i u) (ind _), fun i _ j _ hij ↦ ?_,
    fun i _ j _ hij ↦ ?_, fun i _ ↦ ?_⟩
  · unfold link mass weight
    rw [sum_mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    by_cases hu : P i u = 0
    · simp [hu]
    by_cases hv : P j v = 0
    · simp [hv]
    by_cases h : G.Adj u v
    · rw [conf, ite_eq_left h, ite_eq_left ⟨v, hv, h⟩, ite_eq_left ⟨u, hu, h.symm⟩]
      simp
    · rw [conf, ite_eq_right h, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (h0 i u) (ind _)) (mul_nonneg (h0 j v) (ind _))
  · unfold link weight
    rw [sum_div]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases hu : P i u = 0
    · simp [hu]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h0 i u)
    split_ifs with h
    · exact (single_le_sum (f := fun j ↦ mass G P j u) (fun j _ ↦ m0 j u)
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).trans (half i u hu)
    · push Not at h
      refine (sum_eq_zero fun v _ ↦ ?_).le.trans (by norm_num)
      by_cases hv : P j v = 0
      · simp [hv]
      · simp [conf, h v hv]
  · unfold weight
    rw [sum_comm]
    refine (sum_le_sum fun u _ ↦ ?_).trans_eq (h1 i)
    by_cases hu : P i u = 0
    · simp [hu]
    rw [← mul_sum]
    refine mul_le_of_le_one_right (h0 i u) ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : #{j ∈ univ.erase i | ∃ v, P j v ≠ 0 ∧ G.Adj u v} ≤ 1 := by
      refine card_le_one.mpr fun j hj k hk ↦ ?_
      obtain ⟨hj, v, hv, h2⟩ := mem_filter.mp hj
      obtain ⟨hk, v', hv', h3⟩ := mem_filter.mp hk
      exact one i j k u v v' (ne_of_mem_erase hj).symm (ne_of_mem_erase hk).symm hu hv hv' h2 h3
    exact_mod_cast this

end ClearRows.Links
