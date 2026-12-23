module

public import ClearRows.Light.Corner
public import ClearRows.Light.Heads
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import ClearRows.Light.Triangle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The average over two labels

`x` and `y` are the labels of the two arbitrary rows, with the probabilities `p x` and `q y`, and
`M x y` is `1` for a conflict. They add `d x i` and `e y i` to the number of the row `i`.

* `half_le`: the average of the values over the pairs `x`, `y` without conflict is at least `1 / 2`.
-/

@[expose] public section

namespace ClearRows.Light

open Finset

variable {I X Y : Type*} [DecidableEq I] [Fintype X] [Fintype Y]

/-- The conditions for the numbers from one of the two rows. -/
structure Law (p m : X → ℝ) (U : I → ℝ) (d : X → I → ℝ) (s : Finset I) : Prop where
  nonneg : ∀ x, ∀ i ∈ s, 0 ≤ d x i
  le : ∀ x, ∀ i ∈ s, d x i ≤ U i
  sum_le : ∀ x, ∑ i ∈ s, d x i ≤ m x
  mean_le : ∀ i ∈ s, 2 * ∑ x, p x * d x i ≤ U i

variable {p m : X → ℝ} {q m' : Y → ℝ} {M : X → Y → ℝ} {U V : I → ℝ} {d : X → I → ℝ}
  {e : Y → I → ℝ} {s : Finset I} {W l : I → I → ℝ} {a b : I} {w : ℝ}

lemma fold_add (u v : I → ℝ) :
    fold a b w (fun i ↦ u i + v i) = fun i ↦ fold a b w u i + fold a b w v i := by
  funext i
  unfold fold
  split_ifs
  · ring
  · rfl

/-- The conditions stay when two rows are merged. -/
lemma Law.fold (h : Law p m U d s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (w0 : 0 ≤ w)
    (w1 : w ≤ 1) : Law p m (fold a b w U) (fun x ↦ fold a b w (d x)) (s.erase b) := by
  refine ⟨fun x i hi ↦ ?_, fun x i hi ↦ ?_, fun x ↦ ?_, fun i hi ↦ ?_⟩
  · unfold Light.fold
    split_ifs
    exacts [add_nonneg (h.nonneg x a ha) (mul_nonneg w0 (h.nonneg x b hb)),
      h.nonneg x i (mem_of_mem_erase hi)]
  · unfold Light.fold
    split_ifs
    exacts [add_le_add (h.le x a ha) (mul_le_mul_of_nonneg_left (h.le x b hb) w0),
      h.le x i (mem_of_mem_erase hi)]
  · have h1 := h.sum_le x
    have ha' : a ∈ s.erase b := mem_erase.mpr ⟨hab, ha⟩
    rw [← add_sum_erase _ _ hb, ← add_sum_erase _ _ ha'] at h1
    have e : ∑ i ∈ (s.erase b).erase a, Light.fold a b w (d x) i =
        ∑ i ∈ (s.erase b).erase a, d x i :=
      sum_congr rfl fun i hi ↦ ite_eq_right (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ ha', e, Light.fold, ite_eq_left rfl]
    linarith [mul_le_of_le_one_left (h.nonneg x b hb) w1]
  · unfold Light.fold
    split_ifs
    · have h1 := h.mean_le a ha
      have h2 := mul_le_mul_of_nonneg_left (h.mean_le b hb) w0
      simp only [mul_add, sum_add_distrib, mul_left_comm _ w, ← mul_sum] at h2 ⊢
      linarith
    · exact h.mean_le i (mem_of_mem_erase hi)

lemma form_mean (l : I → I → ℝ) (s : Finset I) (d : X → I → ℝ) (e : Y → I → ℝ) :
    ∑ ω : X × Y, p ω.1 * q ω.2 * form l s (d ω.1) (e ω.2) =
      form l s (fun i ↦ ∑ x, p x * d x i) fun i ↦ ∑ y, q y * e y i := by
  have h (i j : I) : ∑ ω : X × Y, p ω.1 * q ω.2 * (d ω.1 i * e ω.2 j) =
      (∑ x, p x * d x i) * ∑ y, q y * e y j := by
    rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  unfold form
  simp only [mul_sum s]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, sum_add_distrib, h, mul_sum (s.erase i)]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  rw [← h, sum_mul]
  exact sum_congr rfl fun ω _ ↦ by ring

variable (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (p1 : ∑ x, p x = 1) (q1 : ∑ y, q y = 1)
  (M0 : ∀ x y, 0 ≤ M x y) (M1 : ∀ x y, M x y ≤ 1) (hm : ∀ x, m x ≤ 1) (hm' : ∀ y, m' y ≤ 1)
  (mean : ∑ x, p x * m x + ∑ y, q y * m' y ≤ 2 - 4 * ∑ x, ∑ y, p x * q y * M x y)

include hp hq p1 q1 M0 M1 hm hm' mean

/-- The bound, if `U i + V i > 1` for all rows, or if there is one row only. -/
lemma half_le_of_heads (hF : Frame (fun i ↦ U i + V i) W l s) (hd : Law p m U d s)
    (he : Law q m' V e s) (hc : ∀ i ∈ s, AtCorner (fun i ↦ U i + V i) W s i)
    (heads : ∀ i ∈ s, (s.erase i).Nonempty → 1 < U i + V i) :
    1 / 2 ≤ ∑ ω : X × Y, p ω.1 * q ω.2 * (1 - M ω.1 ω.2) *
      val (fun i ↦ d ω.1 i + e ω.2 i) l s := by
  have link {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (h : l i j ≠ 0) : W i j ≠ 0 :=
    fun h0 ↦ h (le_antisymm ((hF.le_mul i hi j hj hij).trans_eq (by rw [h0, zero_mul]))
      (hF.nonneg i hi j hj hij))
  have key (ω : X × Y) : 1 - form l s (d ω.1) (e ω.2) ≤
      val (fun i ↦ d ω.1 i + e ω.2 i) l s := by
    have sy := hF.system (d := fun i ↦ d ω.1 i + e ω.2 i)
      (fun i hi ↦ add_nonneg (hd.nonneg _ i hi) (he.nonneg _ i hi))
      fun i hi ↦ add_le_add (hd.le _ i hi) (he.le _ i hi)
    refine one_sub_form_le_val hF.symm (fun i hi j hj k hk hij hik h1 h2 ↦ ?_) hF.nonneg
      (fun i hi j hj hij ↦ (sy.le_weight i hi j hj hij).trans (hF.weight_le i hi j hj hij))
      (fun i hi j hj hij ↦ ?_) (hd.nonneg _) (he.nonneg _) ((hd.sum_le _).trans (hm _))
      ((he.sum_le _).trans (hm' _))
    · have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
      by_contra hjk
      have h3 := ((hc i hi).two hj' (mem_erase.mpr ⟨hik.symm, hk⟩) hjk (link hi hj hij h1)
        (link hi hk hik h2)).1
      exact absurd (heads i hi ⟨j, hj'⟩) h3.not_gt
    · have h1 := sy.sum_le i hi
      have h2 := single_le_sum (f := W i) (fun k hk ↦ hF.weight_nonneg i hi k
        (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm) (mem_erase.mpr ⟨hij.symm, hj⟩)
      linarith [sy.le_weight i hi j hj hij]
  have pq (ω : X × Y) : 0 ≤ p ω.1 * q ω.2 := mul_nonneg (hp _) (hq _)
  have low : ∑ ω : X × Y, (p ω.1 * q ω.2 - p ω.1 * q ω.2 * M ω.1 ω.2 -
      p ω.1 * q ω.2 * form l s (d ω.1) (e ω.2)) ≤ ∑ ω : X × Y, p ω.1 * q ω.2 *
        (1 - M ω.1 ω.2) * val (fun i ↦ d ω.1 i + e ω.2 i) l s := by
    refine sum_le_sum fun ω _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (key ω)
      (mul_nonneg (pq ω) (sub_nonneg.mpr (M1 ω.1 ω.2)))
    have h2 := mul_nonneg (mul_nonneg (pq ω) (M0 ω.1 ω.2))
      (form_nonneg (hd.nonneg ω.1) (he.nonneg ω.2) hF.nonneg)
    linarith
  refine le_trans ?_ low
  have h1 : ∑ ω : X × Y, p ω.1 * q ω.2 = 1 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, p1, q1, one_mul]
  have h2 : ∑ ω : X × Y, p ω.1 * q ω.2 * M ω.1 ω.2 = ∑ x, ∑ y, p x * q y * M x y :=
    Fintype.sum_prod_type _
  rw [sum_sub_distrib, sum_sub_distrib, h1, h2, form_mean]
  have h3 := form_le (l := l) (W := W) (U := U) (V := V) (u := fun i ↦ ∑ x, p x * d x i)
    (v := fun i ↦ ∑ y, q y * e y i) hF.symm hF.nonneg hF.weight_nonneg hF.le_mul (fun i hi ↦ ?_)
    hF.sum_le (fun i hi ↦ sum_nonneg fun x _ ↦ mul_nonneg (hp x) (hd.nonneg x i hi))
    (fun i hi ↦ sum_nonneg fun y _ ↦ mul_nonneg (hq y) (he.nonneg y i hi)) hd.mean_le he.mean_le
  · have h4 : ∑ i ∈ s, ∑ x, p x * d x i ≤ ∑ x, p x * m x := by
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hd.sum_le x) (hp x)
    have h5 : ∑ i ∈ s, ∑ y, q y * e y i ≤ ∑ y, q y * m' y := by
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (he.sum_le y) (hq y)
    linarith
  · rcases (s.erase i).eq_empty_or_nonempty with h4 | h4
    · rw [h4, sum_empty]
      exact zero_le_one
    · linarith [hF.sum_le i hi, heads i hi h4]

/-- **The bound for the average.** -/
theorem half_le (hF : Frame (fun i ↦ U i + V i) W l s) (hd : Law p m U d s)
    (he : Law q m' V e s) : 1 / 2 ≤ ∑ ω : X × Y, p ω.1 * q ω.2 * (1 - M ω.1 ω.2) *
      val (fun i ↦ d ω.1 i + e ω.2 i) l s := by
  induction hn : #s using Nat.strong_induction_on generalizing s U V W l d e with
  | _ n ih =>
    subst hn
    have g0 (ω : X × Y) : 0 ≤ p ω.1 * q ω.2 * (1 - M ω.1 ω.2) :=
      mul_nonneg (mul_nonneg (hp _) (hq _)) (sub_nonneg.mpr (M1 _ _))
    have δ0 (ω : X × Y) (i : I) (hi : i ∈ s) : 0 ≤ d ω.1 i + e ω.2 i :=
      add_nonneg (hd.nonneg _ i hi) (he.nonneg _ i hi)
    have δ1 (ω : X × Y) (i : I) (hi : i ∈ s) : d ω.1 i + e ω.2 i ≤ U i + V i :=
      add_le_add (hd.le _ i hi) (he.le _ i hi)
    have U0 (i : I) (hi : i ∈ s) : 0 ≤ U i + V i := add_nonneg
      ((mul_nonneg zero_le_two (sum_nonneg fun x _ ↦
        mul_nonneg (hp x) (hd.nonneg x i hi))).trans (hd.mean_le i hi))
      ((mul_nonneg zero_le_two (sum_nonneg fun y _ ↦
        mul_nonneg (hq y) (he.nonneg y i hi))).trans (he.mean_le i hi))
    obtain ⟨W', l', hF', hc, le⟩ := exists_corner (δ := fun ω : X × Y ↦ fun i ↦ d ω.1 i + e ω.2 i)
      g0 δ0 δ1 U0 hF
    refine le_trans ?_ le
    by_cases heads : ∀ i ∈ s, (s.erase i).Nonempty → 1 < U i + V i
    · exact half_le_of_heads hp hq p1 q1 M0 M1 hm hm' mean hF' hd he hc heads
    push Not at heads
    obtain ⟨b, hb, hne, hT⟩ := heads
    obtain ⟨a, ha, n, h1⟩ := hc b hb hne
    obtain ⟨hab, has⟩ := mem_erase.mp ha
    have one : W' b a = 1 := by
      rw [h1 a ha, corner, ite_eq_left rfl, min_eq_right (by linarith)]
    have w0 := hF'.weight_nonneg a has b hb hab
    have w1 := hF'.weight_le a has b hb hab
    have hd' := hd.fold has hb hab w0 w1
    have he' := he.fold has hb hab w0 w1
    have lt := card_erase_lt_of_mem hb
    by_cases light : ∀ j ∈ (s.erase b).erase a, foldWeight a b W' a j ≤ 1
    · have hF2 := hF'.fold has hb hab one light
      rw [fold_add] at hF2
      refine (ih _ lt hF2 hd' he' rfl).trans (sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left ?_ (g0 ω))
      rw [← fold_add]
      exact val_fold_le (hF'.system (δ0 ω) (δ1 ω)) has hb hab one
    · push Not at light
      obtain ⟨k, hk, heavy⟩ := light
      obtain ⟨hka, hk'⟩ := mem_erase.mp hk
      obtain ⟨hF2, h2⟩ := triangle hF' hc has hb hab one hk heavy
      rw [fold_add, fold_add] at hF2
      have ha' : a ∈ s.erase b := mem_erase.mpr ⟨hab, has⟩
      refine (ih _ (card_erase_le.trans_lt lt) hF2
        (hd'.fold ha' hk' hka.symm zero_le_one le_rfl)
        (he'.fold ha' hk' hka.symm zero_le_one le_rfl) rfl).trans (sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left ?_ (g0 ω))
      rw [← fold_add, ← fold_add]
      exact h2 _ (δ0 ω) (δ1 ω)

end ClearRows.Light
