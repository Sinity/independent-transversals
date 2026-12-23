module

public import ClearSets.ManyClear.Meet
public import ClearSets.ManyClear.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairs and rings

`Matched ν K`: each row either has conflicts with one other row only, or consists of two halves with
conflicts in one other row each.
`coeff_le_moment`: for such a system the mean number of sets of `m` clear rows is at least the
coefficient of `z ^ m` in the product of `1 + c i * z`, where `c i` is the probability that the row
`i` is clear.
-/

@[expose] public section

namespace ClearSets

open Finset ClearRows.Links Polynomial
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {ν : I → V × Bool → ℝ}
  {K : SimpleGraph (I × (V × Bool))}

/-- The conflicts lie within pairs of rows and between matched halves. -/
structure Matched (ν : I → V × Bool → ℝ) (K : SimpleGraph (I × (V × Bool)))
    (pair : I → Option I) (link : I × Bool → Option (I × Bool)) : Prop where
  link_row : ∀ x y, link x = some y → pair x.1 = none
  half : ∀ i, pair i = none → ∀ b, ∑ v, ν i (v, b) = 1 / 2
  adj : ∀ i u a k v b, K.Adj (i, (u, a)) (k, (v, b)) → pair i = some k ∨ link (i, a) = some (k, b)

/-- The weight of the labels of the row `i` whose conflicts are in the row `j`. -/
noncomputable def share (pair : I → Option I) (link : I × Bool → Option (I × Bool)) (i j : I) : ℝ :=
  if pair i = some j then 1 else ∑ a, if (link (i, a)).map Prod.fst = some j then 1 / 2 else 0

variable {pair : I → Option I} {link : I × Bool → Option (I × Bool)}

omit [Fintype I] in
lemma load_eq_zero (hm : Matched ν K pair link) {i k : I} {v : V} {a : Bool}
    (h1 : pair i ≠ some k) (h2 : (link (i, a)).map Prod.fst ≠ some k) :
    load ν K (i, (v, a)) k = 0 :=
  sum_eq_zero fun q _ ↦ ite_eq_right fun hA ↦ by
    rcases hm.adj _ _ _ _ _ _ hA with h3 | h3
    · exact h1 h3
    · exact h2 (by rw [h3]; rfl)

omit [Fintype I] [Fintype V] in
lemma share_values (i j : I) :
    share pair link i j = 0 ∨ share pair link i j = 1 / 2 ∨ share pair link i j = 1 := by
  rw [share]
  split_ifs
  · exact .inr (.inr rfl)
  · rw [Fintype.sum_bool]
    split_ifs <;> norm_num

variable (h : System ν K) (hm : Matched ν K pair link)
include h hm

lemma meet_le_half (i j : I) : meet ν K i j ≤ share pair link i j / 2 := by
  have l1 (p : V × Bool) : load ν K (i, p) j ≤ 1 / 2 :=
    (single_le_sum (fun k _ ↦ load_nonneg h.law (i, p) k) (mem_univ j)).trans (h.sum_load (i, p))
  rw [share]
  split_ifs with h1
  · calc meet ν K i j ≤ ∑ p, ν i p * (1 / 2) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (l1 p) (h.nonneg i p)
      _ = 1 / 2 := by rw [← sum_mul, h.sum_one, one_mul]
  · rw [meet, Fintype.sum_prod_type_right, sum_div]
    refine sum_le_sum fun a _ ↦ ?_
    split_ifs with h2
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h2
      calc ∑ v, ν i (v, a) * load ν K (i, (v, a)) j ≤ ∑ v, ν i (v, a) * (1 / 2) :=
            sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (l1 _) (h.nonneg i _)
        _ = 1 / 2 / 2 := by
            rw [← sum_mul, hm.half i (hm.link_row _ _ hy)]
            norm_num
    · rw [zero_div]
      exact (sum_eq_zero fun v _ ↦ by rw [load_eq_zero hm h1 h2, mul_zero]).le

lemma halves : Halves (meet ν K) (share pair link) univ := by
  have v0 (i j : I) : 0 ≤ share pair link i j := by
    rcases share_values i j with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨⟨meet_symm, fun i _ j _ _ ↦ meet_nonneg h.law i j, fun i _ j _ _ ↦ v0 i j,
    fun i _ j _ _ ↦ ?_, fun i _ j _ _ ↦ meet_le_half h hm i j, fun i _ ↦ ?_⟩,
      fun i _ j _ _ ↦ share_values i j⟩
  · have h1 := meet_le_half h hm i j
    have h2 := meet_le_half h hm j i
    rw [meet_symm j i] at h2
    rcases share_values i j with h3 | h3 | h3 <;>
      rcases share_values j i with h4 | h4 | h4 <;> rw [h3] at h1 ⊢ <;> rw [h4] at h2 ⊢ <;>
        linarith
  · refine (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) fun j _ _ ↦ v0 i j).trans ?_
    rcases hp : pair i with _ | k
    · simp only [share, hp, reduceCtorEq, ite_false]
      rw [sum_comm]
      refine (sum_le_card_nsmul univ _ (1 / 2) fun a _ ↦ ?_).trans_eq (by simp)
      rcases (link (i, a)).map Prod.fst with _ | k
      · simp
      · simp
    · have h1 (a : Bool) : link (i, a) = none := by
        rcases h2 : link (i, a) with _ | y
        · rfl
        · exact absurd (hm.link_row _ _ h2) (by simp [hp])
      simp [share, hp, h1]

omit [Fintype I] h in
lemma oneRow : OneRow K (lift ν) := by
  rintro i j k ⟨i', u, a⟩ ⟨j', v, b⟩ ⟨k', v', b'⟩ - - hi hj hk h1 h2
  have e {i i' : I} {p : V × Bool} (h3 : lift ν i (i', p) ≠ 0) : i' = i :=
    by_contra fun h4 ↦ h3 (ite_eq_right h4)
  obtain rfl := e hi
  obtain rfl := e hj
  obtain rfl := e hk
  rcases hm.adj _ _ _ _ _ _ h1 with h3 | h3 <;> rcases hm.adj _ _ _ _ _ _ h2 with h4 | h4
  · exact Option.some_injective _ (h3.symm.trans h4)
  · exact absurd (hm.link_row _ _ h4) (by simp [h3])
  · exact absurd (hm.link_row _ _ h3) (by simp [h4])
  · exact (Prod.ext_iff.mp (Option.some_injective _ (h3.symm.trans h4))).1

lemma rest_eq (i : I) : rest (meet ν K) univ i = free ν K i := by
  have h0 : meet ν K i i = 0 := sum_eq_zero fun p _ ↦ by
    have h1 : load ν K (i, p) i = 0 :=
      sum_eq_zero fun q _ ↦ ite_eq_right fun hA ↦ h.row_ne (i, p) (i, q) hA rfl
    rw [h1, mul_zero]
  have h1 (p : V × Bool) : ∏ k, (1 - load ν K (i, p) k) = 1 - ∑ k, load ν K (i, p) k := by
    obtain ⟨v, a⟩ := p
    by_cases h2 : ∃ j, load ν K (i, (v, a)) j ≠ 0
    · obtain ⟨j, hj⟩ := h2
      have h3 (k : I) (_ : k ∈ univ) (hk : k ≠ j) : load ν K (i, (v, a)) k = 0 := by
        by_contra h4
        have row {l : I} (hl : load ν K (i, (v, a)) l ≠ 0) :
            pair i = some l ∨ (link (i, a)).map Prod.fst = some l := by
          by_contra h5
          push Not at h5
          exact hl (load_eq_zero hm h5.1 h5.2)
        have no {l l' : I} (h5 : pair i = some l) (h6 : (link (i, a)).map Prod.fst = some l') :
            False := by
          obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h6
          exact absurd (hm.link_row _ _ hy) (by simp [h5])
        rcases row hj with h5 | h5 <;> rcases row h4 with h6 | h6
        · exact hk (Option.some_injective _ (h6.symm.trans h5))
        · exact no h5 h6
        · exact no h6 h5
        · exact hk (Option.some_injective _ (h6.symm.trans h5))
      rw [prod_eq_single_of_mem j (mem_univ j) fun k hk hkj ↦ by rw [h3 k hk hkj, sub_zero],
        sum_eq_single_of_mem j (mem_univ j) h3]
    · push Not at h2
      simp [h2]
  rw [rest, sum_erase univ h0, free]
  simp only [h1, mul_sub, mul_one, sum_sub_distrib, h.sum_one, mul_sum]
  rw [sum_comm]
  rfl

/-- **The product and the number of sets of clear rows.** -/
theorem coeff_le_moment (m : ℕ) :
    (∏ i, lin (free ν K i)).coeff m ≤ moment ν K univ m := by
  have h1 := prod_le_mu (halves h hm) m
  rw [coeff_sub, sub_nonneg, ← moment_eq_coeff h.law (oneRow hm)] at h1
  simpa only [rest_eq h hm] using h1

end ClearSets
