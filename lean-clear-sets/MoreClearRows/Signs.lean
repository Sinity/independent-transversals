module

public import ClearSets.ManyClear.Main
public import MoreClearRows.Evaluate
public import MoreClearRows.Homogeneous
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signs of clear rows

Let `s i` be `1` if the row `i` is clear and `-1` if not. If every label has conflicts in at most
one other row, then the mean of the product of `1 + s i * X` over all rows is a matching polynomial.

* `signs_nonneg`: under a condition on the weights, the mean of every elementary symmetric function
  of the numbers `s i` is nonnegative.
-/

@[expose] public section

namespace MoreClearRows

open Finset Polynomial ClearRows.Links
open ClearRows.Homogeneous (psi)
open scoped Classical

section

variable {I V : Type*} [Fintype I] [Fintype V] {P : I → V → ℝ} {G : SimpleGraph V}

/-- `1` if the row `i` is clear and `-1` if not. -/
noncomputable def sign (G : SimpleGraph V) (x : I → V) (i : I) : ℝ :=
  if ∀ j, ¬ G.Adj (x i) (x j) then 1 else -1

/-- The probabilities of conflicts, as a function on pairs. -/
noncomputable def pairLink (G : SimpleGraph V) (P : I → V → ℝ) : Sym2 I → ℝ :=
  Sym2.lift ⟨link G P, link_symm⟩

omit [Fintype V] in
lemma eval_prod_sign (x : I → V) (y : ℝ) : (∏ i, (1 + C (sign G x i) * X)).eval y =
    (1 + y) ^ ClearRows.Links.free G univ x *
      (1 - y) ^ (Fintype.card I - ClearRows.Links.free G univ x) := by
  have h : ClearRows.Links.free G univ x = #{i | ∀ j, ¬ G.Adj (x i) (x j)} :=
    congrArg card (filter_congr fun i _ ↦ by simp)
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset I))
    fun i ↦ ∀ j, ¬ G.Adj (x i) (x j)
  rw [card_univ] at h1
  rw [h, ← h1, Nat.add_sub_cancel_left, eval_prod, ← prod_filter_mul_prod_filter_not univ
    fun i ↦ ∀ j, ¬ G.Adj (x i) (x j)]
  congr 1
  · refine prod_eq_pow_card fun i hi ↦ ?_
    simp [sign, (mem_filter.mp hi).2]
  · refine prod_eq_pow_card fun i hi ↦ ?_
    rw [sign, ite_eq_right (mem_filter.mp hi).2]
    simp [sub_eq_add_neg]

/-- **The mean of the product.** -/
theorem mean_prod_sign (h1 : ∀ i, ∑ u, P i u = 1) (one : OneRow G P) :
    mean P (fun x ↦ ∏ i, (1 + C (sign G x i) * X)) = psi (pairLink G P) univ := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (zero_lt_one' ℝ)).mono fun y hy ↦ ?_)
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have e1 : (1 - y) * (1 + 2 * y / (1 - y)) = 1 + y := by
    field_simp
    ring
  have e2 : (1 - y) ^ 2 * ((1 + 2 * y / (1 - y)) ^ 2 - 1) = 4 * y := by
    linear_combination ((1 - y) * (1 + 2 * y / (1 - y)) + (1 + y)) * e1
  have h2 := eval_mu (q := pairLink G P) e1 e2 univ
  have h3 : mu (fun i j ↦ pairLink G P s(i, j)) univ = mu (link G P) univ := rfl
  rw [h3, ← mean_eq_mu h1 one, card_univ, mean, eval_finsetSum, mul_sum] at h2
  have h4 : (psi (pairLink G P) univ).eval y =
      matchingSum (1 + y) (fun e ↦ -(4 * y * pairLink G P e)) univ := by
    simp only [psi, matchingSum, eval_finsetSum, eval_mul, eval_pow, eval_prod,
      ClearRows.Homogeneous.w, ClearRows.Homogeneous.u, eval_add, eval_one, eval_X, eval_neg,
      eval_ofNat, eval_C]
    refine sum_congr rfl fun M _ ↦ congrArg _ (prod_congr rfl fun e _ ↦ ?_)
    ring
  rw [Set.mem_ofPred_eq, h4, ← h2, mean, eval_finsetSum]
  refine sum_congr rfl fun x _ ↦ ?_
  have h5 : ClearRows.Links.free G univ x ≤ Fintype.card I := card_le_univ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h5
  rw [eval_mul, eval_mul, eval_C, eval_prod_sign, eval_pow, eval_w, eval_C, hk, Nat.add_sub_cancel_left,
    ← e1, mul_pow, pow_add]
  ring

omit [Fintype V] in
/-- The coefficients of the product are the elementary symmetric functions. -/
lemma coeff_prod_sign (x : I → V) (m : ℕ) : (∏ i, (1 + C (sign G x i) * X)).coeff m =
    ∑ S ∈ powersetCard m univ, ∏ i ∈ S, sign G x i := by
  rw [prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul, coeff_X_pow]
  split_ifs with h2 h3 h3
  exacts [mul_one _, absurd h2.symm h3, absurd h3.symm h2, mul_zero _]

/-- The rows `i` and `j` have no conflicts with other rows, and the loads are at most `1 / 2`. -/
def SeparateRows (G : SimpleGraph V) (P : I → V → ℝ) (i j : I) : Prop :=
  (∀ u, P i u ≠ 0 → mass G P j u ≤ 1 / 2) ∧
    ∀ k, k ≠ i → k ≠ j → ∀ v, P k v ≠ 0 → ∀ u, (P i u ≠ 0 ∨ P j u ≠ 0) → ¬ G.Adj u v

omit [Fintype I] in
lemma link_eq_zero {i k : I} (h : ∀ u, P i u ≠ 0 → ∀ v, P k v ≠ 0 → ¬ G.Adj u v) :
    link G P i k = 0 := by
  refine sum_eq_zero fun u _ ↦ ?_
  by_cases hu : P i u = 0
  · rw [hu, zero_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun v _ ↦ ?_)
  by_cases hv : P k v = 0
  · rw [hv, zero_mul]
  · rw [conf, ite_eq_right (h u hu v hv), mul_zero]

/-- **No coefficient of the mean is negative.** -/
theorem nonneg_mean_prod_sign (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (one : OneRow G P)
    (half : ∀ i j, i ≠ j → weight G P i j ≤ 1 / 2 ∨ SeparateRows G P i j) :
    Nonneg (mean P fun x ↦ ∏ i, (1 + C (sign G x i) * X)) := by
  rw [mean_prod_sign h1 one]
  have c0 (u v : V) : 0 ≤ conf G u v := by unfold conf; split_ifs <;> norm_num
  have m0 (j : I) (u : V) : 0 ≤ mass G P j u := sum_nonneg fun v _ ↦ mul_nonneg (h0 j v) (c0 u v)
  have ind (c : Prop) [Decidable c] : (0 : ℝ) ≤ if c then 1 else 0 := by split_ifs <;> norm_num
  refine ClearRows.Homogeneous.psi_nonneg (v := weight G P)
    (fun i _ j _ _ ↦ sum_nonneg fun u _ ↦ mul_nonneg (h0 i u) (m0 j u))
    (fun i _ j _ _ ↦ sum_nonneg fun u _ ↦ mul_nonneg (h0 i u) (ind _)) (fun i _ j _ _ ↦ ?_)
    (fun i _ ↦ ?_) fun i _ j _ hij ↦ (half i j hij).imp_right fun h ↦ ⟨?_, fun k _ hki hkj ↦
      ⟨link_eq_zero fun u hu v hv ↦ h.2 k hki hkj v hv u (.inl hu),
        link_eq_zero fun u hu v hv ↦ h.2 k hki hkj v hv u (.inr hu)⟩⟩
  · change link G P i j ≤ _
    unfold link mass weight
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
  · change ∑ u, P i u * mass G P j u ≤ 1 / 2
    calc ∑ u, P i u * mass G P j u ≤ ∑ u, P i u * (1 / 2) := sum_le_sum fun u _ ↦ by
          by_cases hu : P i u = 0
          · simp [hu]
          · exact mul_le_mul_of_nonneg_left (h.1 u hu) (h0 i u)
      _ = 1 / 2 := by rw [← sum_mul, h1, one_mul]

end

/-! ### Rows with different sets of labels -/

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)] {μ : ∀ i, V i → ℝ}
  {G : SimpleGraph (Σ i, V i)}

open ClearSets (common common_self sum_common)

omit [Fintype I] [∀ i, Fintype (V i)] in
lemma common_ne_zero (h0 : ∀ i v, 0 ≤ μ i v) {i : I} {p : Σ i, V i} (hp : common μ i p ≠ 0) :
    ∃ v, p = ⟨i, v⟩ ∧ 0 < μ i v := by
  obtain ⟨i', v⟩ := p
  obtain rfl : i' = i := by_contra fun h ↦ hp (ite_eq_right h)
  rw [common_self] at hp
  exact ⟨v, rfl, (h0 _ v).lt_of_ne' hp⟩

/-- **The mean of every elementary symmetric function of the signs is nonnegative.** -/
theorem signs_nonneg (h0 : ∀ i v, 0 ≤ μ i v) (h1 : ∀ i, ∑ v, μ i v = 1)
    (one : ∀ i u k v l v', i ≠ k → i ≠ l → 0 < μ i u → 0 < μ k v → 0 < μ l v' →
      G.Adj ⟨i, u⟩ ⟨k, v⟩ → G.Adj ⟨i, u⟩ ⟨l, v'⟩ → k = l)
    (half : ∀ i k, i ≠ k → (∑ u with ∃ v, 0 < μ k v ∧ G.Adj ⟨i, u⟩ ⟨k, v⟩, μ i u ≤ 1 / 2) ∨
      ((∀ u, 0 < μ i u → ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) ∧
        ∀ l, l ≠ i → l ≠ k → ∀ w, 0 < μ l w → (∀ u, 0 < μ i u → ¬ G.Adj ⟨i, u⟩ ⟨l, w⟩) ∧
          ∀ v, 0 < μ k v → ¬ G.Adj ⟨k, v⟩ ⟨l, w⟩)) (m : ℕ) :
    0 ≤ ∑ x : ∀ i, V i, (∏ i, μ i (x i)) * ∑ S ∈ powersetCard m univ, ∏ i ∈ S,
      if ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩ then (1 : ℝ) else -1 := by
  have one' : OneRow G (common μ) := by
    intro i k l p q q' hik hil hp hq hq' h2 h3
    obtain ⟨u, rfl, hu⟩ := common_ne_zero h0 hp
    obtain ⟨v, rfl, hv⟩ := common_ne_zero h0 hq
    obtain ⟨v', rfl, hv'⟩ := common_ne_zero h0 hq'
    exact one i u k v l v' hik hil hu hv hv' h2 h3
  have half' (i k : I) (hik : i ≠ k) :
      weight G (common μ) i k ≤ 1 / 2 ∨ SeparateRows G (common μ) i k := by
    refine (half i k hik).imp (fun h2 ↦ ?_) fun ⟨h2, h3⟩ ↦ ⟨fun p hp ↦ ?_,
      fun l hli hlk q hq p hp ↦ ?_⟩
    · refine le_trans (le_of_eq ?_) h2
      rw [weight, sum_filter, ← sum_common i fun p ↦
        if ∃ v, 0 < μ k v ∧ G.Adj p ⟨k, v⟩ then μ p.1 p.2 else 0]
      refine sum_congr rfl fun p _ ↦ ?_
      have e : (∃ q, common μ k q ≠ 0 ∧ G.Adj p q) ↔ ∃ v, 0 < μ k v ∧ G.Adj p ⟨k, v⟩ := by
        constructor
        · rintro ⟨q, hq, hA⟩
          obtain ⟨v, rfl, hv⟩ := common_ne_zero h0 hq
          exact ⟨v, hv, hA⟩
        · rintro ⟨v, hv, hA⟩
          exact ⟨⟨k, v⟩, by rw [common_self]; exact hv.ne', hA⟩
      simp only [e]
      unfold common
      split_ifs <;> simp
    · obtain ⟨u, rfl, hu⟩ := common_ne_zero h0 hp
      refine le_trans (le_of_eq ?_) (h2 u hu)
      rw [mass, ← sum_common k fun q ↦ if G.Adj ⟨i, u⟩ q then μ q.1 q.2 else 0]
      refine sum_congr rfl fun q _ ↦ ?_
      simp only [common, conf]
      split_ifs <;> simp
    · obtain ⟨w, rfl, hw⟩ := common_ne_zero h0 hq
      rcases hp with hp | hp
      · obtain ⟨u, rfl, hu⟩ := common_ne_zero h0 hp
        exact (h3 l hli hlk w hw).1 u hu
      · obtain ⟨v, rfl, hv⟩ := common_ne_zero h0 hp
        exact (h3 l hli hlk w hw).2 v hv
  have key := nonneg_mean_prod_sign (G := G) (P := common μ)
    (fun i p ↦ by rw [common]; split_ifs; exacts [h0 _ _, le_rfl])
    (fun i ↦ by simp only [common, sum_common i fun p ↦ μ p.1 p.2, h1]) one' half' m
  refine key.trans_eq ?_
  simp only [mean, finsetSum_coeff, coeff_C_mul, coeff_prod_sign]
  symm
  refine Fintype.sum_of_injective (fun (x : ∀ i, V i) i ↦ (⟨i, x i⟩ : Σ i, V i))
    (fun x y hxy ↦ funext fun i ↦ eq_of_heq (Sigma.mk.inj (congrFun hxy i)).2) _ _
      (fun x hx ↦ ?_) fun x ↦ ?_
  · obtain ⟨i, hi⟩ : ∃ i, (x i).1 ≠ i := by
      by_contra h2
      push Not at h2
      refine hx ⟨fun i ↦ h2 i ▸ (x i).2, funext fun i ↦ ?_⟩
      exact Sigma.ext (h2 i).symm (by simp)
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · refine congrArg₂ _ (prod_congr rfl fun i _ ↦ (common_self i (x i)).symm)
      (sum_congr rfl fun S _ ↦ prod_congr rfl fun i _ ↦ if_congr ?_ rfl rfl)
    refine forall_congr' fun k ↦ ⟨fun h hA ↦ h ?_ hA, fun h _ ↦ h⟩
    rintro rfl
    exact G.irrefl hA

end MoreClearRows
