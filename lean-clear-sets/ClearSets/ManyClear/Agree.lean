module

public import ClearSets.ManyClear.Clear
import ClearSets.ManyClear.Law
public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unions of rings

In a union of rings the row `σ i` follows the row `i`, each row has a half `A i`, and the labels
outside `A i` are in conflict with those of `A (σ i)`.

* `Rings.card_clear`: the number of clear rows is the number of rows `i` such that the rows `i` and
  `σ i` both take a label in their halves `A`, or both do not.
* `Rings.moment_eq_iff`: the mean number of sets of `m` clear rows is `n.choose m / 2 ^ m` if and
  only if all rings have more than `m` rows.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}
  {σ : Equiv.Perm I} {A : I → Set V}

/-- A union of rings. Labels of weight zero do not count. -/
structure Rings (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (σ : Equiv.Perm I) (A : I → Set V) :
    Prop where
  half : ∀ i, (∑ v, if v ∈ A i then μ i v else 0) = 1 / 2
  adj : ∀ i u k v, 0 < μ i u → 0 < μ k v →
    (G.Adj (i, u) (k, v) ↔ (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i))

/-- The rows `i` and `σ i` take the same half. -/
def Same (σ : Equiv.Perm I) (A : I → Set V) (x : I → V) (i : I) : Prop :=
  x i ∈ A i ↔ x (σ i) ∈ A (σ i)

/-- The probability that `Same` holds for all rows in `S`. -/
noncomputable def agree (μ : I → V → ℝ) (σ : Equiv.Perm I) (A : I → Set V) (S : Finset I) : ℝ :=
  mean μ fun x ↦ if ∀ i ∈ S, Same σ A x i then 1 else 0

lemma Rings.card_clear (hR : Rings μ G σ A) {x : I → V} (hx : ∀ i, 0 < μ i (x i)) :
    #(clear G univ x) = #{i | Same σ A x i} := by
  have c1 (i : I) : i ∈ clear G univ x ↔
      (x i ∉ A i → x (σ i) ∉ A (σ i)) ∧ ∀ k, i = σ k → x i ∈ A i → x k ∈ A k := by
    simp only [mem_clear, mem_univ, true_and, true_implies, hR.adj _ _ _ _ (hx _) (hx _)]
    constructor
    · exact fun h ↦ ⟨fun h1 h2 ↦ h (σ i) (.inl ⟨rfl, h1, h2⟩),
        fun k hk h1 ↦ by_contra fun h2 ↦ h k (.inr ⟨hk, h2, h1⟩)⟩
    · rintro ⟨h1, h2⟩ k (⟨rfl, h3, h4⟩ | ⟨h3, h4, h5⟩)
      exacts [h1 h3 h4, h4 (h2 k h3 h5)]
  have c2 (i : I) : i ∈ clear G univ x ∧ x i ∉ A i ↔ Same σ A x i ∧ x i ∉ A i := by
    rw [c1, Same]
    tauto
  have c3 (i : I) : σ i ∈ clear G univ x ∧ x (σ i) ∈ A (σ i) ↔ Same σ A x i ∧ x i ∈ A i := by
    rw [c1, Same]
    constructor
    · rintro ⟨h, h3⟩
      have := h.2 i rfl h3
      tauto
    · rintro ⟨h1, h2⟩
      have h3 := h1.mp h2
      exact ⟨⟨fun h ↦ absurd h3 h, fun k hk _ ↦ σ.injective hk ▸ h2⟩, h3⟩
  rw [← card_filter_add_card_filter_not (s := clear G univ x) fun i ↦ x i ∈ A i,
    ← card_filter_add_card_filter_not (s := ({i | Same σ A x i} : Finset I)) fun i ↦ x i ∈ A i]
  refine congrArg₂ _ ?_ (congrArg card ?_)
  · symm
    refine card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i _ k _ h ↦ σ.injective h) fun i hi ↦ ?_
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_filter.mpr ((c3 i).mpr hi)
    · refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← c3, σ.apply_symm_apply]
      exact mem_filter.mp hi
  · ext i
    simp only [mem_filter, mem_univ, true_and]
    exact c2 i

omit [Fintype I] in
lemma sum_not_mem (h : Law μ) (i : I) (half : (∑ v, if v ∈ A i then μ i v else 0) = 1 / 2) :
    (∑ v, if v ∉ A i then μ i v else 0) = 1 / 2 := by
  have h1 : (∑ v, if v ∈ A i then μ i v else 0) + (∑ v, if v ∉ A i then μ i v else 0) = 1 := by
    rw [← sum_add_distrib, ← h.sum_one i]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ A i <;> simp [hv]
  linarith

variable (h : Law μ) (half : ∀ i, (∑ v, if v ∈ A i then μ i v else 0) = 1 / 2)
include h half

/-- A row whose successor is not in the set. -/
lemma agree_erase {S : Finset I} {i : I} (hi : i ∈ S) (hS : σ i ∉ S) :
    agree μ σ A S = 1 / 2 * agree μ σ A (S.erase i) := by
  have hne : i ≠ σ i := fun e ↦ hS (e ▸ hi)
  have e (x : I → V) (v : V) :
      (if ∀ l ∈ S, Same σ A (update x (σ i) v) l then (1 : ℝ) else 0) =
        (if x i ∈ A i ↔ v ∈ A (σ i) then 1 else 0) *
          if ∀ l ∈ S.erase i, Same σ A x l then 1 else 0 := by
    have h1 : (∀ l ∈ S, Same σ A (update x (σ i) v) l) ↔
        (x i ∈ A i ↔ v ∈ A (σ i)) ∧ ∀ l ∈ S.erase i, Same σ A x l := by
      have h2 (l : I) (hl : l ∈ S.erase i) :
          Same σ A (update x (σ i) v) l ↔ Same σ A x l := by
        have h5 : l ≠ σ i := fun h3 ↦ hS (h3 ▸ mem_of_mem_erase hl)
        have h6 : σ l ≠ σ i := fun h3 ↦ ne_of_mem_erase hl (σ.injective h3)
        rw [Same, Same, update_of_ne h5, update_of_ne h6]
      have h3 : Same σ A (update x (σ i) v) i ↔ (x i ∈ A i ↔ v ∈ A (σ i)) := by
        rw [Same, update_of_ne hne, update_self]
      rw [← h3, ← forall₂_congr h2]
      exact ⟨fun h4 ↦ ⟨h4 i hi, fun l hl ↦ h4 l (mem_of_mem_erase hl)⟩, fun h4 l hl ↦
        if hli : l = i then hli ▸ h4.1 else h4.2 l (mem_erase.mpr ⟨hli, hl⟩)⟩
    by_cases h4 : x i ∈ A i ↔ v ∈ A (σ i)
    · by_cases h5 : ∀ l ∈ S.erase i, Same σ A x l
      · rw [ite_eq_left (h1.mpr ⟨h4, h5⟩), ite_eq_left h4, ite_eq_left h5, one_mul]
      · rw [ite_eq_right fun h6 ↦ h5 (h1.mp h6).2, ite_eq_right h5, mul_zero]
    · rw [ite_eq_right fun h6 ↦ h4 (h1.mp h6).1, ite_eq_right h4, zero_mul]
  rw [agree, mean_row h (σ i), agree, ← mean_mul_left]
  simp only [e, ← mean_mul_left]
  rw [← mean_sum]
  refine congrArg _ (funext fun x ↦ ?_)
  simp only [← mul_assoc]
  rw [← sum_mul]
  refine congrArg (· * _) ?_
  simp only [mul_ite, mul_one, mul_zero]
  by_cases hx : x i ∈ A i
  · simpa only [hx, true_iff] using half (σ i)
  · simpa only [hx, false_iff] using sum_not_mem h (σ i) (half (σ i))

/-- A set that contains all successors. -/
lemma le_agree {S : Finset I} (h0 : S.Nonempty) (hS : ∀ i ∈ S, σ i ∈ S) :
    2 * (1 / 2) ^ #S ≤ agree μ σ A S := by
  have h1 : (mean μ fun x ↦ ∏ i ∈ S, if x i ∈ A i then (1 : ℝ) else 0) = (1 / 2) ^ #S := by
    rw [mean_prod h S fun i v ↦ if v ∈ A i then 1 else 0]
    simp only [mul_ite, mul_one, mul_zero, half, prod_const]
  have h2 : (mean μ fun x ↦ ∏ i ∈ S, if x i ∉ A i then (1 : ℝ) else 0) = (1 / 2) ^ #S := by
    rw [mean_prod h S fun i v ↦ if v ∉ A i then 1 else 0]
    simp only [mul_ite, mul_one, mul_zero, sum_not_mem h _ (half _), prod_const]
  rw [two_mul]
  nth_rw 1 [← h1]
  rw [← h2, ← mean_add]
  refine mean_mono h fun x _ ↦ ?_
  rw [prod_boole, prod_boole]
  obtain ⟨i, hi⟩ := h0
  by_cases h3 : ∀ i ∈ S, x i ∈ A i
  · rw [ite_eq_left h3, ite_eq_right fun h4 ↦ h4 i hi (h3 i hi), add_zero,
      ite_eq_left (show ∀ i ∈ S, Same σ A x i from
        fun i hi ↦ iff_of_true (h3 i hi) (h3 _ (hS i hi)))]
  by_cases h4 : ∀ i ∈ S, x i ∉ A i
  · rw [ite_eq_right h3, ite_eq_left h4, zero_add,
      ite_eq_left (show ∀ i ∈ S, Same σ A x i from
        fun i hi ↦ iff_of_false (h4 i hi) (h4 _ (hS i hi)))]
  · rw [ite_eq_right h3, ite_eq_right h4, add_zero]
    split_ifs <;> norm_num

/-- The probability is `1 / 2 ^ #S`, or larger if `S` contains a full ring. -/
lemma agree_eq (S : Finset I) :
    ((∃ T ⊆ S, T.Nonempty ∧ ∀ i ∈ T, σ i ∈ T) → (1 / 2) ^ #S < agree μ σ A S) ∧
      ((¬ ∃ T ⊆ S, T.Nonempty ∧ ∀ i ∈ T, σ i ∈ T) → agree μ σ A S = (1 / 2) ^ #S) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  have p0 : (0 : ℝ) < (1 / 2) ^ #S := by positivity
  by_cases h1 : ∃ i ∈ S, σ i ∉ S
  · obtain ⟨i, hi, hS⟩ := h1
    obtain ⟨ih1, ih2⟩ := ih _ (erase_ssubset hi)
    have e : ((1 : ℝ) / 2) ^ #S = 1 / 2 * (1 / 2) ^ #(S.erase i) := by
      rw [← card_erase_add_one hi, pow_succ']
    rw [agree_erase h half hi hS, e]
    constructor
    · rintro ⟨T, hT, h2, h3⟩
      exact mul_lt_mul_of_pos_left (ih1 ⟨T, fun l hl ↦ mem_erase.mpr
        ⟨fun h4 ↦ hS (hT (h3 i (h4 ▸ hl))), hT hl⟩, h2, h3⟩) (by norm_num)
    · intro h2
      rw [ih2 fun ⟨T, hT, h3⟩ ↦ h2 ⟨T, hT.trans (erase_subset i S), h3⟩]
  · push Not at h1
    rcases S.eq_empty_or_nonempty with rfl | h0
    · refine ⟨fun ⟨T, hT, h2, _⟩ ↦ absurd (subset_empty.mp hT) h2.ne_empty, fun _ ↦ ?_⟩
      simp [agree, mean_const h]
    · have h2 := le_agree h half h0 h1
      exact ⟨fun _ ↦ by linarith, fun h3 ↦ absurd ⟨S, subset_rfl, h0, h1⟩ h3⟩

omit half in
lemma Rings.moment_eq (hR : Rings μ G σ A) (m : ℕ) :
    moment μ G univ m = ∑ S ∈ powersetCard m univ, agree μ σ A S := by
  simp only [agree]
  rw [← mean_sum, moment]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ∏ i, μ i (x i) = 0
  · rw [hx, zero_mul, zero_mul]
  refine congrArg _ ?_
  dsimp only
  rw [num, hR.card_clear fun i ↦ (h.nonneg i (x i)).lt_of_ne'
    (prod_ne_zero_iff.mp hx i (mem_univ i)), ← card_powersetCard, sum_boole]
  refine congrArg _ (congrArg card ?_)
  ext S
  simp only [mem_powersetCard, mem_filter, true_and, subset_iff, mem_univ, implies_true]
  exact and_comm

omit half in
/-- **Equality for a union of rings.** -/
theorem Rings.moment_eq_iff (hR : Rings μ G σ A) {m : ℕ} (hm : m ≤ Fintype.card I) :
    moment μ G univ m = (Fintype.card I).choose m / 2 ^ m ↔
      ∀ i k, 0 < k → k ≤ m → (σ ^ k) i ≠ i := by
  have e : ((Fintype.card I).choose m : ℝ) / 2 ^ m =
      ∑ S ∈ powersetCard m (univ : Finset I), (1 / 2 : ℝ) ^ #S := by
    rw [sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2], sum_const, card_powersetCard,
      card_univ, nsmul_eq_mul, one_div_pow, mul_one_div]
  have le (S : Finset I) : (1 / 2 : ℝ) ^ #S ≤ agree μ σ A S := by
    by_cases h1 : ∃ T ⊆ S, T.Nonempty ∧ ∀ i ∈ T, σ i ∈ T
    exacts [((agree_eq h hR.half S).1 h1).le, ((agree_eq h hR.half S).2 h1).ge]
  rw [hR.moment_eq h, e, eq_comm, sum_eq_sum_iff_of_le fun S _ ↦ le S]
  constructor
  · intro h1 i k k0 hk hi
    let T : Finset I := (range k).image fun l ↦ (σ ^ l) i
    have hT : #T ≤ m := card_image_le.trans ((card_range k).trans_le hk)
    obtain ⟨S, hTS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ T) hT
      (hm.trans_eq card_univ.symm)
    refine ((agree_eq h hR.half S).1 ⟨T, hTS, ⟨_, mem_image_of_mem _ (mem_range.mpr k0)⟩,
      fun l hl ↦ ?_⟩).ne (h1 S (mem_powersetCard.mpr ⟨subset_univ S, hS⟩))
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
    have h2 : σ ((σ ^ j) i) = (σ ^ (j + 1)) i := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h2]
    rcases (Nat.succ_le_of_lt (mem_range.mp hj)).lt_or_eq with h3 | h3
    · exact mem_image_of_mem _ (mem_range.mpr h3)
    · rw [show j + 1 = k from h3, hi]
      exact mem_image.mpr ⟨0, mem_range.mpr k0, rfl⟩
  · intro h1 S hS
    refine ((agree_eq h hR.half S).2 ?_).symm
    rintro ⟨T, hTS, ⟨i, hi⟩, hT⟩
    have hTm : #T ≤ m := (card_le_card hTS).trans_eq (mem_powersetCard.mp hS).2
    have h2 (k : ℕ) : (σ ^ k) i ∈ T := by
      induction k with
      | zero => exact hi
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hT _ ih
    obtain ⟨a, ha, b, hb, hab, h3⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (#T + 1)) (t := T) (f := fun k ↦ (σ ^ k) i) (by simp) fun k _ ↦ h2 k
    have key {a b : ℕ} (hb : b ∈ range (#T + 1)) (hab : a < b) (h3 : (σ ^ a) i = (σ ^ b) i) :
        False := by
      have hb := mem_range.mp hb
      refine h1 i (b - a) (by omega) (by omega) ((σ ^ a).injective ?_)
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h3]
    rcases hab.lt_or_gt with h4 | h4
    · exact key hb h4 h3
    · exact key ha h4 h3.symm

end ClearSets
