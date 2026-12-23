module

public import Mathlib.GroupTheory.Perm.Fin
public import Rows.Equality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inequality for all graphs

The certificates prove a lower bound for the probability of no conflict that does not need the union
condition. Besides `n! / n ^ n` it has two more terms, which are defined here for a graph on the
labels.

* `unionTerm`: the mean of `1 - m(N(x) ∪ N(y))` over the pairs of conflicts `x ~ y`, `x' ~ y`.
* `spread`: the mean of `D(x) ^ 2`, where `D(x)` is the sum of the squared deviations of the
  conflict masses of `x` from `1 / n`.
* `mean_slackPoly`, `sum_deviation`: the terms of the certificate are multiples of these two.
* `add_terms_le`: the inequality, if the certificate holds.
-/

@[expose] public section

open Finset

namespace Rows

/-! ### Sums over the orders of the rows -/

lemma sum_perm_fst {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 1)), f (π 0) = n.factorial * ∑ i, f i := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  simp [Fintype.card_perm]

/-- The other rows are those after the first one. -/
lemma sum_succ_eq {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (f : Fin (n + 1) → ℝ) :
    ∑ r : Fin n, f (π r.succ) = ∑ j with π 0 ≠ j, f j := by
  have h := Fin.sum_univ_succ fun r ↦ f (π r)
  rw [Equiv.sum_comp π f] at h
  rw [filter_ne, sum_erase_eq_sub (mem_univ _), h, add_sub_cancel_left]

lemma sum_perm_pair {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 2)), f (π 0) (π 1) =
      n.factorial * ∑ i, ∑ j with i ≠ j, f i j := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have h (e : Equiv.Perm (Fin (n + 1))) : f (Equiv.Perm.decomposeFin.symm (p, e) 0)
      (Equiv.Perm.decomposeFin.symm (p, e) 1) = f p (Equiv.swap 0 p (e 0).succ) := by
    rw [← Fin.succ_zero_eq_one, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [h]
  rw [sum_perm_fst fun q ↦ f p (Equiv.swap 0 p q.succ), sum_succ_eq (Equiv.swap 0 p) (f p),
    Equiv.swap_apply_left]

/-! ### The terms for a weighted conflict graph -/

namespace ConflictGraph

variable {n : ℕ} {V : Type*} [Fintype V]

/-- The expectation of a function of three different labels. -/
lemma sum_partProb_three (G : ConflictGraph n V) (π : Equiv.Perm (Fin n)) {p q r : Part n}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (f : V → V → V → ℝ) :
    ∑ a, G.partProb π a * f (a p) (a q) (a r) = ∑ x, G.prob (π p.1) x *
      ∑ y, G.prob (π q.1) y * ∑ z, G.prob (π r.1) z * f x y z := by
  classical
  have single (u u' u'' : V → ℝ) : ∑ a, G.partProb π a * (u (a p) * u' (a q) * u'' (a r)) =
      (∑ v, G.prob (π p.1) v * u v) * ((∑ v, G.prob (π q.1) v * u' v) *
        ∑ v, G.prob (π r.1) v * u'' v) := by
    have h := prod_univ_sum (fun _ : Part n ↦ (univ : Finset V)) fun k v ↦ G.prob (π k.1) v *
      ((if k = p then u v else 1) * (if k = q then u' v else 1) * if k = r then u'' v else 1)
    rw [Fintype.piFinset_univ, ← prod_subset (subset_univ {p, q, r}) fun k _ hk ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2.1, hk.2.2, sum_prob], prod_insert (by simp [hpq, hpr]),
      prod_insert (by simp [hqr]), prod_singleton] at h
    simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, hpq, hpr, hqr, hpq.symm,
      hpr.symm, hqr.symm, ite_false, one_mul, mul_one] at h
    exact h.symm
  have expand (a : Part n → V) : f (a p) (a q) (a r) = ∑ x, ∑ y, ∑ z,
      ((if a p = x then 1 else 0) * (if a q = y then 1 else 0) * if a r = z then 1 else 0) *
        f x y z := by
    simp
  simp only [expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  have h := single (if · = x then 1 else 0) (if · = y then 1 else 0) (if · = z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [← mul_assoc, ← mul_assoc, mul_assoc (G.prob _ x), ← h, sum_mul]
  exact sum_congr rfl fun a _ ↦ by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]

/-- Without conflicts inside the two rows, `nearWeight` is the weight of the union. -/
lemma nearWeight_eq (G : ConflictGraph (n + 2) V) (π : Equiv.Perm (Fin (n + 2))) {x z : V}
    (hx : ∀ t, G.prob (π 0) t * G.c x t = 0) (hz : ∀ t, G.prob (π 1) t * G.c z t = 0) :
    G.nearWeight π x z = ∑ t, G.weight t * (G.c x t + G.c z t - G.c x t * G.c z t) := by
  rw [nearWeight, sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← G.sum_prob_perm π t, Fin.sum_univ_succ, Fin.sum_univ_succ, ← sum_mul, Fin.succ_zero_eq_one]
  linear_combination (G.c z t - 1) * hx t + (G.c x t - 1) * hz t

end ConflictGraph

/-! ### The terms for a graph on the labels -/

section

variable {n : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)]

open scoped Classical in
/-- The mean value of `1 - m(N(x) ∪ N(y))`, counted only if `x ~ y` and `x' ~ y`. -/
noncomputable def unionTerm (w : (Σ i, L i) → ℝ) (H : SimpleGraph (Σ i, L i)) : ℝ :=
  (∑ i, ∑ j with i ≠ j, ∑ x : L i, ∑ x' : L i, ∑ y : L j with
    H.Adj ⟨i, x⟩ ⟨j, y⟩ ∧ H.Adj ⟨i, x'⟩ ⟨j, y⟩, w ⟨i, x⟩ * w ⟨i, x'⟩ * w ⟨j, y⟩ *
      (1 - ∑ z with (z.1 ≠ i ∧ H.Adj ⟨i, x⟩ z) ∨ (z.1 ≠ j ∧ H.Adj ⟨j, y⟩ z), w z)) / (n * (n - 1))

open scoped Classical in
/-- The mean value of `D(x) ^ 2`, where `D(x)` is the sum of `(m_j(x) - 1 / n) ^ 2` over the other
rows `j`, and `m_j(x)` is the weight of the labels of the row `j` in conflict with `x`. -/
noncomputable def spread (w : (Σ i, L i) → ℝ) (H : SimpleGraph (Σ i, L i)) : ℝ :=
  (∑ i, ∑ x : L i, w ⟨i, x⟩ *
    (∑ j with i ≠ j, ((∑ y with H.Adj ⟨i, x⟩ ⟨j, y⟩, w ⟨j, y⟩) - 1 / n) ^ 2) ^ 2) / n

variable {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
  (H : SimpleGraph (Σ i, L i))

lemma sum_prob_mul (i : Fin n) (f : (Σ i, L i) → ℝ) :
    ∑ v, (ofSimpleGraph nonneg total H).prob i v * f v = ∑ x : L i, w ⟨i, x⟩ * f ⟨i, x⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun k hk ↦
    sum_eq_zero fun x _ ↦ mul_eq_zero_of_left (ite_eq_right hk) _]
  exact sum_congr rfl fun x _ ↦ congrArg (· * _) (ite_eq_left rfl)

lemma prob_mul_c_eq_zero (i : Fin n) (x : L i) (t : Σ i, L i) :
    (ofSimpleGraph nonneg total H).prob i t * (ofSimpleGraph nonneg total H).c ⟨i, x⟩ t = 0 := by
  by_cases h : t.1 = i
  · exact mul_eq_zero_of_right _ (ite_eq_right fun h' ↦ h'.1 h)
  · exact mul_eq_zero_of_left (ite_eq_right h) _

end

section

variable {m : ℕ} {L : Fin (m + 2) → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}
  (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (H : SimpleGraph (Σ i, L i))

/-- The slack term of the certificate is a multiple of `unionTerm`. -/
theorem mean_slackPoly : (ofSimpleGraph nonneg total H).mean
    (eval (ofSimpleGraph nonneg total H) (slackPoly (m + 2))) =
      (m + 2).factorial * unionTerm w H := by
  classical
  set G := ofSimpleGraph nonneg total H with hG
  have hc {i j : Fin (m + 2)} (hij : i ≠ j) (x : L i) (y : L j) :
      G.c ⟨i, x⟩ ⟨j, y⟩ = if H.Adj ⟨i, x⟩ ⟨j, y⟩ then 1 else 0 :=
    if_congr (and_iff_right hij.symm) rfl rfl
  have order (π : Equiv.Perm (Fin (m + 2))) : ∑ a, G.partProb π a *
      (G.c (a (0, 0)) (a (1, 0)) * G.c (a (0, 1)) (a (1, 0)) *
        (1 - G.nearWeight π (a (0, 0)) (a (1, 0)))) =
      ∑ x : L (π 0), ∑ x' : L (π 0), ∑ y : L (π 1) with
        H.Adj ⟨π 0, x⟩ ⟨π 1, y⟩ ∧ H.Adj ⟨π 0, x'⟩ ⟨π 1, y⟩,
          w ⟨π 0, x⟩ * w ⟨π 0, x'⟩ * w ⟨π 1, y⟩ * (1 - ∑ z with
            (z.1 ≠ π 0 ∧ H.Adj ⟨π 0, x⟩ z) ∨ (z.1 ≠ π 1 ∧ H.Adj ⟨π 1, y⟩ z), w z) := by
    have hπ : π 0 ≠ π 1 := π.injective.ne (by simp)
    rw [G.sum_partProb_three π (p := (0, 0)) (q := (0, 1)) (r := (1, 0)) (by simp) (by simp)
      (by simp) fun x x' z ↦ G.c x z * G.c x' z * (1 - G.nearWeight π x z)]
    simp only [hG, sum_prob_mul]
    simp only [← hG, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ ?_
    rw [sum_filter]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [G.nearWeight_eq π (prob_mul_c_eq_zero nonneg total H _ x)
      (prob_mul_c_eq_zero nonneg total H _ y), sum_union_eq nonneg total, hc hπ, hc hπ]
    split_ifs with h1 h2 h3 <;> simp_all [mul_assoc]
  rw [show eval G (slackPoly (m + 2)) = _ from funext (eval_slackPoly G), G.mean_slack_eq,
    sum_congr rfl fun π _ ↦ order π, sum_perm_pair fun i j ↦ ∑ x : L i, ∑ x' : L i, ∑ y : L j with
      H.Adj ⟨i, x⟩ ⟨j, y⟩ ∧ H.Adj ⟨i, x'⟩ ⟨j, y⟩, w ⟨i, x⟩ * w ⟨i, x'⟩ * w ⟨j, y⟩ *
        (1 - ∑ z with (z.1 ≠ i ∧ H.Adj ⟨i, x⟩ z) ∨ (z.1 ≠ j ∧ H.Adj ⟨j, y⟩ z), w z),
    unionTerm, Nat.factorial_succ, Nat.factorial_succ]
  have h1 : ((m + 2 : ℕ) : ℝ) - 1 = (m + 1 : ℕ) := by push_cast; ring
  rw [h1]
  push_cast
  field_simp
  ring

/-- The squared deviations of the certificate are a multiple of `spread`. -/
theorem sum_deviation : ∑ π, ∑ x, (ofSimpleGraph nonneg total H).prob (π 0) x *
    (ofSimpleGraph nonneg total H).deviation (m := m + 1) π x ^ 2 =
      (m + 2).factorial * spread w H := by
  classical
  set G := ofSimpleGraph nonneg total H with hG
  have scaled (S : ℝ) : (m + 1).factorial * S = (m + 2).factorial * (S / (m + 2 : ℕ)) := by
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    field_simp
    ring
  have order (π : Equiv.Perm (Fin (m + 2))) :
      ∑ x, G.prob (π 0) x * G.deviation (m := m + 1) π x ^ 2 = ∑ x : L (π 0), w ⟨π 0, x⟩ *
        (∑ j with π 0 ≠ j, ((∑ y with H.Adj ⟨π 0, x⟩ ⟨j, y⟩, w ⟨j, y⟩) -
          1 / (m + 2 : ℕ)) ^ 2) ^ 2 := by
    rw [hG, sum_prob_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [ConflictGraph.deviation, sum_succ_eq π fun j ↦
      (∑ t, (ofSimpleGraph nonneg total H).prob j t *
        (ofSimpleGraph nonneg total H).c ⟨π 0, x⟩ t - 1 / (m + 1 + 1 : ℕ)) ^ 2]
    congr 2
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_prob_mul, sum_filter]
    congr 2
    refine sum_congr rfl fun y _ ↦ ?_
    simp [ofSimpleGraph, (mem_filter.mp hj).2.symm]
  rw [sum_congr rfl fun π _ ↦ order π, sum_perm_fst fun i ↦ ∑ x : L i, w ⟨i, x⟩ *
    (∑ j with i ≠ j, ((∑ y with H.Adj ⟨i, x⟩ ⟨j, y⟩, w ⟨j, y⟩) - 1 / (m + 2 : ℕ)) ^ 2) ^ 2,
    spread]
  exact scaled _

open scoped Classical in
include nonneg total in
/-- **The inequality for all graphs**, if the certificate holds. -/
theorem add_terms_le {a b K slack scale : ℕ} (hs : 0 < scale)
    (h : ∀ G : ConflictGraph (m + 2) (Σ i, L i),
      K * ∑ π, ∑ x, G.prob (π 0) x * G.deviation (m := m + 1) π x ^ 2 +
        slack * G.mean (eval G (slackPoly (m + 2))) ≤
      scale * (G.mean (eval G (goalPoly (m + 2))) - a / b * G.mean fun _ ↦ 1)) :
    a / b + slack / scale * unionTerm w H + K / scale * spread w H ≤
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have h := h (ofSimpleGraph nonneg total H)
  rw [sum_deviation, mean_slackPoly, mean_goalPoly, ConflictGraph.mean_one] at h
  have hs : (0 : ℝ) < scale := by exact_mod_cast hs
  have hf : (0 : ℝ) < (m + 2).factorial := by positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos hs hf)
  calc _ = K * ((m + 2).factorial * spread w H) + slack * ((m + 2).factorial * unionTerm w H) +
        scale * (a / b * (m + 2).factorial) := by field_simp; ring
    _ ≤ _ := by linarith

end

end Rows
