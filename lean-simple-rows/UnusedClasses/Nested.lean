module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import UnusedClasses.Weighted

/-!
# Nested neighbourhoods in every row

If the conflicts of the labels are nested in every row, then a random choice is free of conflicts at
least with the probability for independent conflicts between the rows (`prod_le_weighted`). The label
of one row after another is averaged, with Chebyshev's inequality `prod_mean_le`. The averaged row
`i` leaves the factor `1 - load w t v i` for each label `v` of the other rows.
-/

@[expose] public noncomputable section
open Finset NestedHalves
open Transversals (pairProduct pairProduct_insert)
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ}

/-- The probability of a conflict between random labels of the rows `i` and `j`. -/
def link (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i j : R) : ℝ :=
  ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ j

omit [Fintype R] [LinearOrder R] in
theorem link_comm (symm : ∀ u v, t u v = t v u) (i j : R) : link w t i j = link w t j i := by
  simp only [link, load, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [symm]; ring

section
variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1)
include h0 ht h1

omit h1 [LinearOrder R] in
theorem link_nonneg (i j : R) : 0 ≤ link w t i j :=
  sum_nonneg fun _ _ => mul_nonneg (h0 _) (load_nonneg h0 ht _ _)

omit [LinearOrder R] in
theorem sum_link_le (i : R) (T : Finset R) : ∑ j ∈ T, link w t i j ≤ 1 / 2 := by
  simp only [link]
  rw [sum_comm]
  simp only [← mul_sum]
  calc _ ≤ ∑ a, w ⟨i, a⟩ * (1 / 2) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_load_le h0 ht _ T) (h0 _)
    _ = 1 / 2 := by rw [← sum_mul, h1, one_mul]

omit [LinearOrder R] in
theorem link_le (i j : R) : link w t i j ≤ 1 / 2 := by
  simpa using sum_link_le h0 ht h1 i {j}

theorem prod_le_weighted
    (nested : ∀ r, ∀ a b : L r, (∀ v, t ⟨r, a⟩ v ≤ t ⟨r, b⟩ v) ∨ ∀ v, t ⟨r, b⟩ v ≤ t ⟨r, a⟩ v)
    (S : Finset R) : ∀ T, Disjoint S T →
      (∏ j ∈ S, ∏ i ∈ T, (1 - link w t j i)) * pairProduct S (fun i j => 1 - link w t i j) ≤
        weighted w t (fun v => ∏ i ∈ T, (1 - load w t v i)) S := by
  have L0 (v) (i : R) : 0 ≤ 1 - load w t v i := by linarith [load_le h0 ht v i]
  induction S using Finset.induction_on with
  | empty =>
    intro T _
    simp [pairProduct, weighted_empty h1]
  | insert j S hj ih =>
    intro T hT
    rw [disjoint_insert_left] at hT
    have hd : Disjoint S (insert j T) := disjoint_insert_right.mpr ⟨hj, hT.2⟩
    -- average the label of row `j`
    have h2 : (∏ i ∈ T, (1 - link w t j i)) *
        weighted w t (fun v => ∏ i ∈ insert j T, (1 - load w t v i)) S ≤
          weighted w t (fun v => ∏ i ∈ T, (1 - load w t v i)) (insert j S) := by
      rw [weighted_insert' h1 ht _ hj, weighted, ← mean_const_mul]
      refine mean_mono h0 fun x => ?_
      let f (k : R) (a : L j) : ℝ :=
        if k ∈ T then 1 - load w t ⟨j, a⟩ k else 1 - t ⟨j, a⟩ ⟨k, x k⟩
      have hST : Disjoint T S := hT.2.symm
      have hS {k} (hk : k ∈ S) : k ∉ T := disjoint_left.mp hT.2 hk
      have c := prod_mean_le (s := univ) (p := fun a => w ⟨j, a⟩) (f := f) (fun a _ => h0 _) (h1 j)
        (fun k a => by
          simp only [f]
          split_ifs
          exacts [L0 _ _, sub_nonneg.mpr (ht.le_one _ _)])
        (fun a _ b _ => by
          have mono (a b : L j) (h : ∀ v, t ⟨j, a⟩ v ≤ t ⟨j, b⟩ v) (k) : f k b ≤ f k a := by
            simp only [f]
            split_ifs
            · exact sub_le_sub_left (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (h0 _)) 1
            · exact sub_le_sub_left (h _) 1
          exact (nested j a b).symm.imp (mono b a) (mono a b)) (T ∪ S)
      rw [prod_union hST] at c
      simp only [prod_union hST] at c
      have e1 : ∏ k ∈ T, ∑ a, w ⟨j, a⟩ * f k a = ∏ i ∈ T, (1 - link w t j i) :=
        prod_congr rfl fun k hk => by
          simp only [f, hk, ite_true, mul_sub, mul_one, sum_sub_distrib, h1]
          rfl
      have e2 : ∏ k ∈ S, ∑ a, w ⟨j, a⟩ * f k a = ∏ k ∈ S, (1 - load w t ⟨k, x k⟩ j) :=
        prod_congr rfl fun k hk => by
          simp only [f, hS hk, ite_false, mul_sub, mul_one, sum_sub_distrib, h1, load]
          congr 1
          exact sum_congr rfl fun a _ => by rw [ht.symm]
      have e3 (a) : ∏ k ∈ T, f k a = ∏ i ∈ T, (1 - load w t ⟨j, a⟩ i) :=
        prod_congr rfl fun k hk => by simp only [f, hk, ite_true]
      have e4 (a) : ∏ k ∈ S, f k a = ∏ k ∈ S, (1 - t ⟨j, a⟩ ⟨k, x k⟩) :=
        prod_congr rfl fun k hk => by simp only [f, hS hk, ite_false]
      simp only [e1, e2, e3, e4] at c
      have p : 0 ≤ (∏ k ∈ S, ∏ i ∈ T, (1 - load w t ⟨k, x k⟩ i)) * free t S x :=
        mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => L0 _ _) (free_nonneg ht S x)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c p)
      simp only [prod_insert hT.1, prod_mul_distrib]
      ring
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (ih _ hd)
      (prod_nonneg fun i _ => by linarith [link_le h0 ht h1 j i])).trans h2)
    rw [prod_insert hj, pairProduct_insert _ _ (fun a b => by rw [link_comm ht.symm]) hj]
    simp only [prod_insert hT.1, prod_mul_distrib]
    have e : ∏ k ∈ S, (1 - link w t k j) = ∏ k ∈ S, (1 - link w t j k) :=
      prod_congr rfl fun k _ => by rw [link_comm ht.symm]
    rw [e]
    ring

/-- The probabilities of the conflicts between any two rows. -/
def totalLink (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, link w t i j

theorem totalLink_le : totalLink w t ≤ Fintype.card R / 4 := by
  have e : totalLink w t = ∑ i, ∑ j with j < i, link w t i j := by
    unfold totalLink
    rw [sum_comm' (t' := univ) (s' := fun j => univ.filter (· < j)) (by simp)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => link_comm ht.symm _ _
  have h2 : totalLink w t + totalLink w t ≤ ∑ _i : R, (1 / 2 : ℝ) := by
    conv_lhs => rw [e]
    conv_lhs =>
      rhs
      rw [← e, totalLink]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_union (disjoint_filter.mpr fun j _ h => h.not_gt)]
    exact sum_link_le h0 ht h1 i _
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  linarith

/-- **Nested conflicts in every row.** -/
theorem rpow_le_mean_free
    (nested : ∀ r, ∀ a b : L r, (∀ v, t ⟨r, a⟩ v ≤ t ⟨r, b⟩ v) ∨ ∀ v, t ⟨r, b⟩ v ≤ t ⟨r, a⟩ v) :
    (2 : ℝ) ^ (-(2 * totalLink w t)) ≤ mean w (free t univ) := by
  have h2 := prod_le_weighted h0 ht h1 nested univ ∅ (disjoint_empty_right _)
  simp only [prod_empty, prod_const_one, one_mul, weighted] at h2
  refine le_trans ?_ h2
  have key (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) : (2 : ℝ) ^ (-(2 * q)) ≤ 1 - q := by
    rw [Real.rpow_def_of_pos two_pos]
    have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-Real.log 2))
      (by linarith : 0 ≤ 1 - 2 * q) (by linarith : 0 ≤ 2 * q) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
      Real.exp_log two_pos] at c
    rw [show Real.log 2 * -(2 * q) = 2 * q * -Real.log 2 by ring]
    linarith
  unfold totalLink pairProduct
  simp only [mul_sum, ← sum_neg_distrib]
  rw [Real.rpow_sum_of_pos two_pos]
  refine prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos two_pos _).le) fun i _ => ?_
  rw [Real.rpow_sum_of_pos two_pos]
  exact prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos two_pos _).le) fun j _ =>
    key _ (link_nonneg h0 ht i j) (link_le h0 ht h1 i j)

end
end UnusedClasses
