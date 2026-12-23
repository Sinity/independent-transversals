module

public import NestedHalves.Mean
public import Transversals.Coins
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Removing a row with nested halves

The conflicts between labels are independent events with probabilities `t u v`. Row `i` consists of
two halves of weight `1 / 2`, and in each half the conflicts of the labels are nested. Then the row
can be removed: the other labels `u` and `v` get an additional conflict, with the probability that
they are in conflict with different halves. The degrees stay at most `1 / 2`
(`removeRow_fractional`), and the probability of no conflict decreases at most by the factor `1 / 2`
(`mean_removeRow`), by Chebyshev's inequality and `Transversals.coins`. The other rows stay nested,
so all nested rows can be removed (`eliminate`).
-/

noncomputable section
open Finset
open Transversals (pairProduct pairProduct_insert coins)
namespace NestedHalves

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The probability that the labels `x r` of the rows in `S` are free of conflicts. -/
def free (t : (Σ r, L r) → (Σ r, L r) → ℝ) (S : Finset R) (x : ∀ r, L r) : ℝ :=
  pairProduct S fun i j => 1 - t ⟨i, x i⟩ ⟨j, x j⟩

/-- Conflict probabilities `t` such that every label has conflicts of weight at most `1 / 2`. -/
structure Fractional (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) : Prop where
  symm : ∀ u v, t u v = t v u
  nonneg : ∀ u v, 0 ≤ t u v
  le_one : ∀ u v, t u v ≤ 1
  row : ∀ u v, u.1 = v.1 → t u v = 0
  degree : ∀ u, ∑ v, w v * t u v ≤ 1 / 2

/-- Within `A` and within its complement, the conflicts of the labels of row `i` are nested. -/
def Nested (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i : R) (A : Finset (L i)) : Prop :=
  ∀ a b, (a ∈ A ↔ b ∈ A) →
    (∀ v, t ⟨i, a⟩ v ≤ t ⟨i, b⟩ v) ∨ ∀ v, t ⟨i, b⟩ v ≤ t ⟨i, a⟩ v

/-- The probability of a conflict between `v` and a random label of the half `A`. -/
def toHalf (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i : R) (A : Finset (L i))
    (v : Σ r, L r) : ℝ :=
  2 * ∑ a ∈ A, w ⟨i, a⟩ * t v ⟨i, a⟩

/-- The conflicts after row `i` is removed. -/
def removeRow [∀ r, DecidableEq (L r)] (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ)
    (i : R) (A : Finset (L i)) (u v : Σ r, L r) : ℝ :=
  if u.1 = i ∨ v.1 = i ∨ u.1 = v.1 then 0 else
    1 - (1 - t u v) *
      (1 - toHalf w t i A u * toHalf w t i Aᶜ v - toHalf w t i Aᶜ u * toHalf w t i A v)

variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {i : R} {A : Finset (L i)}

theorem free_nonneg (ht : Fractional w t) (S : Finset R) (x : ∀ r, L r) : 0 ≤ free t S x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => sub_nonneg.mpr (ht.le_one _ _)

section
variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t)
include h0 ht

omit [LinearOrder R] in
theorem toHalf_nonneg (A : Finset (L i)) (v : Σ r, L r) : 0 ≤ toHalf w t i A v :=
  mul_nonneg zero_le_two (sum_nonneg fun _ _ => mul_nonneg (h0 _) (ht.nonneg _ _))

omit [LinearOrder R] h0 in
/-- The weight of the conflicts with a half. -/
theorem sum_toHalf_le (h0 : ∀ v, 0 ≤ w v) (hA : ∑ a ∈ A, w ⟨i, a⟩ = 1 / 2) :
    ∑ v, w v * toHalf w t i A v ≤ 1 / 2 := by
  have e : ∑ v, w v * toHalf w t i A v = 2 * ∑ a ∈ A, w ⟨i, a⟩ * ∑ v, w v * t ⟨i, a⟩ v := by
    simp only [toHalf, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by rw [ht.symm v]; ring
  have h := sum_le_sum fun a (_ : a ∈ A) => mul_le_mul_of_nonneg_left (ht.degree ⟨i, a⟩) (h0 ⟨i, a⟩)
  rw [← sum_mul, hA] at h
  rw [e]
  linarith

variable [∀ r, DecidableEq (L r)]

omit [Fintype R] [LinearOrder R] h0 ht in
theorem toHalf_add (A : Finset (L i)) (v : Σ r, L r) :
    toHalf w t i A v + toHalf w t i Aᶜ v = 2 * ∑ a, w ⟨i, a⟩ * t v ⟨i, a⟩ := by
  rw [toHalf, toHalf, ← mul_add, sum_add_sum_compl]

omit [LinearOrder R] in
theorem toHalf_add_le (A : Finset (L i)) (v : Σ r, L r) :
    toHalf w t i A v + toHalf w t i Aᶜ v ≤ 1 := by
  have h := single_le_sum (f := fun r => ∑ a, w ⟨r, a⟩ * t v ⟨r, a⟩)
    (fun r _ => sum_nonneg fun a _ => mul_nonneg (h0 _) (ht.nonneg _ _)) (mem_univ i)
  have h' := ht.degree v
  rw [Fintype.sum_sigma] at h'
  rw [toHalf_add]
  linarith

omit [LinearOrder R] in
/-- The probability that `u` and `v` are in conflict with different halves. -/
theorem halves_bounds (A : Finset (L i)) (u v : Σ r, L r) :
    0 ≤ toHalf w t i A u * toHalf w t i Aᶜ v + toHalf w t i Aᶜ u * toHalf w t i A v ∧
      toHalf w t i A u * toHalf w t i Aᶜ v + toHalf w t i Aᶜ u * toHalf w t i A v ≤ 1 := by
  have a1 := toHalf_nonneg h0 ht A u
  have a2 := toHalf_nonneg h0 ht Aᶜ u
  have b1 := toHalf_nonneg h0 ht A v
  have b2 := toHalf_nonneg h0 ht Aᶜ v
  have h1 := toHalf_add_le h0 ht A u
  have h2 := toHalf_add_le h0 ht A v
  have h3 := mul_le_of_le_one_right a1 (by linarith : toHalf w t i Aᶜ v ≤ 1)
  have h4 := mul_le_of_le_one_right a2 (by linarith : toHalf w t i A v ≤ 1)
  exact ⟨add_nonneg (mul_nonneg a1 b2) (mul_nonneg a2 b1), by linarith⟩

/-- **Removing a row**: the new conflicts have weight at most `1 / 2`. -/
theorem removeRow_fractional (hA : ∑ a ∈ A, w ⟨i, a⟩ = 1 / 2)
    (hA' : ∑ a ∈ Aᶜ, w ⟨i, a⟩ = 1 / 2) : Fractional w (removeRow w t i A) where
  symm u v := by
    unfold removeRow
    rw [ht.symm u v]
    refine if_congr ?_ rfl (by ring)
    rw [eq_comm (a := u.1) (b := v.1)]
    tauto
  nonneg u v := by
    unfold removeRow
    split_ifs
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := halves_bounds h0 ht A u v
      have h3 := ht.nonneg u v
      have h4 := mul_le_mul (by linarith : 1 - t u v ≤ 1) (by linarith :
        1 - toHalf w t i A u * toHalf w t i Aᶜ v - toHalf w t i Aᶜ u * toHalf w t i A v ≤ 1)
        (by linarith) zero_le_one
      linarith
  le_one u v := by
    unfold removeRow
    split_ifs
    · exact zero_le_one
    · obtain ⟨h1, h2⟩ := halves_bounds h0 ht A u v
      have := mul_nonneg (sub_nonneg.mpr (ht.le_one u v)) (by linarith :
        0 ≤ 1 - toHalf w t i A u * toHalf w t i Aᶜ v - toHalf w t i Aᶜ u * toHalf w t i A v)
      linarith
  row u v h := ite_eq_left (Or.inr (Or.inr h))
  degree u := by
    by_cases hu : u.1 = i
    · rw [sum_eq_zero fun v _ => by rw [removeRow, ite_eq_left (Or.inl hu), mul_zero]]
      norm_num
    have a1 := toHalf_nonneg h0 ht A u
    have a2 := toHalf_nonneg h0 ht Aᶜ u
    have bound : ∀ v, w v * removeRow w t i A u v ≤ w v * (if v.1 = i then 0 else t u v) +
        (toHalf w t i A u * (w v * toHalf w t i Aᶜ v) +
          toHalf w t i Aᶜ u * (w v * toHalf w t i A v)) := by
      intro v
      obtain ⟨h1, h2⟩ := halves_bounds h0 ht A u v
      have h3 := ht.nonneg u v
      have h4 := mul_nonneg (h0 v) h1
      have h5 : removeRow w t i A u v ≤ (if v.1 = i then 0 else t u v) +
          (toHalf w t i A u * toHalf w t i Aᶜ v + toHalf w t i Aᶜ u * toHalf w t i A v) := by
        unfold removeRow
        by_cases hv : v.1 = i
        · rw [ite_eq_left (Or.inr (Or.inl hv)), ite_eq_left hv]
          linarith
        · rw [ite_eq_right hv]
          split_ifs
          · linarith
          · have := mul_nonneg h3 h1
            linarith
      have := mul_le_mul_of_nonneg_left h5 (h0 v)
      linarith
    have total : ∑ v, w v * (if v.1 = i then 0 else t u v) + ∑ a, w ⟨i, a⟩ * t u ⟨i, a⟩ =
        ∑ v, w v * t u v := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma, ← add_sum_erase univ _ (mem_univ i),
        ← add_sum_erase univ (fun r => ∑ a, w ⟨r, a⟩ * t u ⟨r, a⟩) (mem_univ i)]
      have : ∑ r ∈ univ.erase i, ∑ a : L r, w ⟨r, a⟩ * (if r = i then 0 else t u ⟨r, a⟩) =
          ∑ r ∈ univ.erase i, ∑ a, w ⟨r, a⟩ * t u ⟨r, a⟩ :=
        sum_congr rfl fun r hr => by simp only [ite_eq_right (ne_of_mem_erase hr)]
      rw [this]
      simp only [ite_true, mul_zero, sum_const_zero]
      ring
    have h := sum_le_sum fun v (_ : v ∈ univ) => bound v
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
    have h1 := mul_le_mul_of_nonneg_left (sum_toHalf_le ht h0 hA') a1
    have h2 := mul_le_mul_of_nonneg_left (sum_toHalf_le ht h0 hA) a2
    have h3 := toHalf_add (w := w) (t := t) A u
    have h4 := ht.degree u
    linarith

theorem Nested.removeRow {j : R} {B : Finset (L j)} (hB : Nested t j B) (A : Finset (L i)) :
    Nested (removeRow w t i A) j B := by
  have key : ∀ a b, (∀ v, t ⟨j, a⟩ v ≤ t ⟨j, b⟩ v) →
      ∀ v, NestedHalves.removeRow w t i A ⟨j, a⟩ v ≤ NestedHalves.removeRow w t i A ⟨j, b⟩ v := by
    intro a b h v
    unfold NestedHalves.removeRow
    by_cases hc : j = i ∨ v.1 = i ∨ j = v.1
    · rw [ite_eq_left hc, ite_eq_left hc]
    rw [ite_eq_right hc, ite_eq_right hc]
    have mono : ∀ C : Finset (L i), toHalf w t i C ⟨j, a⟩ ≤ toHalf w t i C ⟨j, b⟩ := fun C =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _) (h0 _))
        zero_le_two
    have h1 := mul_le_mul_of_nonneg_right (mono A) (toHalf_nonneg h0 ht Aᶜ v)
    have h2 := mul_le_mul_of_nonneg_right (mono Aᶜ) (toHalf_nonneg h0 ht A v)
    have h3 := (halves_bounds h0 ht A ⟨j, b⟩ v).2
    refine sub_le_sub_left (mul_le_mul (sub_le_sub_left (h v) 1) (by linarith) (by linarith)
      (sub_nonneg.mpr (ht.le_one _ _))) 1
  intro a b hab
  exact (hB a b hab).imp (key a b) (key b a)

omit [LinearOrder R] [∀ r, DecidableEq (L r)] in
/-- One nested half behaves at least as well as a single label. -/
theorem half_le (hA : ∑ a ∈ A, w ⟨i, a⟩ = 1 / 2)
    (hn : ∀ a ∈ A, ∀ b ∈ A, (∀ v, t ⟨i, a⟩ v ≤ t ⟨i, b⟩ v) ∨ ∀ v, t ⟨i, b⟩ v ≤ t ⟨i, a⟩ v)
    (S : Finset R) (x : ∀ r, L r) :
    1 / 2 * ∏ j ∈ S, (1 - toHalf w t i A ⟨j, x j⟩) ≤
      ∑ a ∈ A, w ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩) := by
  have h := prod_mean_le (s := A) (p := fun a => 2 * w ⟨i, a⟩)
    (f := fun j a => 1 - t ⟨i, a⟩ ⟨j, x j⟩) (fun a _ => mul_nonneg zero_le_two (h0 _))
    (by rw [← mul_sum, hA]; norm_num) (fun j a => sub_nonneg.mpr (ht.le_one _ _))
    (fun a ha b hb => (hn a ha b hb).symm.imp (fun h j => sub_le_sub_left (h _) 1)
      fun h j => sub_le_sub_left (h _) 1) S
  have e : ∀ j, ∑ a ∈ A, 2 * w ⟨i, a⟩ * (1 - t ⟨i, a⟩ ⟨j, x j⟩) =
      1 - toHalf w t i A ⟨j, x j⟩ := fun j => by
    simp only [mul_sub, mul_one, sum_sub_distrib, toHalf]
    rw [← mul_sum, hA, mul_sum]
    congr 1
    · norm_num
    · exact sum_congr rfl fun a _ => by rw [ht.symm]; ring
  simp only [e] at h
  simp only [mul_assoc, ← mul_sum] at h
  linarith

/-- **Removing a row** costs at most a factor `1 / 2`. -/
theorem mean_removeRow (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (hA : ∑ a ∈ A, w ⟨i, a⟩ = 1 / 2)
    (hA' : ∑ a ∈ Aᶜ, w ⟨i, a⟩ = 1 / 2) (hn : Nested t i A) {S : Finset R} (hi : i ∉ S) :
    1 / 2 * mean w (free (removeRow w t i A) S) ≤ mean w (free t (insert i S)) := by
  rw [← mean_const_mul, ← mean_update h1 i (free t (insert i S))]
  refine mean_mono h0 fun x => ?_
  have ne : ∀ j ∈ S, j ≠ i := fun j hj h => hi (h ▸ hj)
  have e1 : ∀ a, free t (insert i S) (Function.update x i a) =
      (∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩)) * free t S x := by
    intro a
    unfold free
    rw [pairProduct_insert _ _ (fun _ _ => by rw [ht.symm]) hi]
    congr 1
    · exact prod_congr rfl fun j hj => by
        rw [Function.update_self, Function.update_of_ne (ne j hj)]
    · exact prod_congr rfl fun j hj => prod_congr rfl fun k hk => by
        dsimp only
        rw [Function.update_of_ne (ne j hj), Function.update_of_ne (ne k (mem_filter.mp hk).1)]
  have e2 : free (removeRow w t i A) S x = free t S x * ∏ j ∈ S, ∏ k ∈ S.filter (j < ·),
      (1 - toHalf w t i A ⟨j, x j⟩ * toHalf w t i Aᶜ ⟨k, x k⟩ -
        toHalf w t i Aᶜ ⟨j, x j⟩ * toHalf w t i A ⟨k, x k⟩) := by
    unfold free pairProduct
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨hk, hjk⟩ := mem_filter.mp hk
    dsimp only
    rw [removeRow, ite_eq_right (by
      rintro (h | h | h)
      exacts [ne j hj h, ne k hk h, hjk.ne h]), sub_sub_cancel]
  have h2 := coins S (fun j => toHalf w t i A ⟨j, x j⟩) (fun j => toHalf w t i Aᶜ ⟨j, x j⟩)
    (fun j _ => toHalf_nonneg h0 ht _ _) (fun j _ => toHalf_nonneg h0 ht _ _)
    fun j _ => toHalf_add_le h0 ht _ _
  have h3 := half_le h0 ht hA (fun a ha b hb => hn a b (iff_of_true ha hb)) S x
  have h4 := half_le h0 ht hA'
    (fun a ha b hb => hn a b (iff_of_false (mem_compl.mp ha) (mem_compl.mp hb))) S x
  have h5 : ∑ a, w ⟨i, a⟩ * free t (insert i S) (Function.update x i a) =
      free t S x * (∑ a ∈ A, w ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩) +
        ∑ a ∈ Aᶜ, w ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩)) := by
    rw [sum_add_sum_compl, mul_sum]
    exact sum_congr rfl fun a _ => by rw [e1]; ring
  rw [h5, e2]
  beta_reduce at h2
  have h6 := mul_le_mul_of_nonneg_left h2 (free_nonneg ht S x)
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (free_nonneg ht S x)
  linarith

end

/-- All values of `f` are rational numbers. -/
def Rational {α : Sort*} (f : α → ℝ) : Prop := ∀ a, f a ∈ (Rat.castHom ℝ).fieldRange

omit [Fintype R] in
theorem removeRow_rational [∀ r, DecidableEq (L r)] (hw : Rational w) (ht : ∀ u, Rational (t u))
    (A : Finset (L i)) (u : Σ r, L r) : Rational (removeRow w t i A u) := by
  have half : ∀ (C : Finset (L i)) v, toHalf w t i C v ∈ (Rat.castHom ℝ).fieldRange := fun C v =>
    mul_mem (ofNat_mem _ 2) (sum_mem fun a _ => mul_mem (hw _) (ht _ _))
  intro v
  unfold removeRow
  split_ifs
  · exact zero_mem _
  · exact sub_mem (one_mem _) (mul_mem (sub_mem (one_mem _) (ht u v))
      (sub_mem (sub_mem (one_mem _) (mul_mem (half _ _) (half _ _)))
        (mul_mem (half _ _) (half _ _))))

/-- **Removing all nested rows.** -/
theorem eliminate [∀ r, DecidableEq (L r)] (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1)
    (hw : Rational w) {A : ∀ r, Finset (L r)} (K N : Finset R) :
    ∀ t : (Σ r, L r) → (Σ r, L r) → ℝ, Disjoint N K → Fractional w t → (∀ u, Rational (t u)) →
      (∀ i ∈ N, ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) → (∀ i ∈ N, Nested t i (A i)) →
      ∃ t', Fractional w t' ∧ (∀ u, Rational (t' u)) ∧
        (1 / 2) ^ N.card * mean w (free t' K) ≤ mean w (free t (N ∪ K)) := by
  induction N using Finset.induction_on with
  | empty =>
    intro t _ ht hr _ _
    exact ⟨t, ht, hr, by rw [card_empty, pow_zero, one_mul, empty_union]⟩
  | insert i N hi ih =>
    intro t hd ht hr half nested
    rw [disjoint_insert_left] at hd
    have hA := half i (mem_insert_self i N)
    have hA' : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2 := by
      have := sum_add_sum_compl (A i) fun a => w ⟨i, a⟩
      rw [h1, hA] at this
      linarith
    obtain ⟨t', h2, h3, h4⟩ := ih (removeRow w t i (A i)) hd.2 (removeRow_fractional h0 ht hA hA')
      (removeRow_rational hw hr _) (fun j hj => half j (mem_insert_of_mem hj))
      fun j hj => (nested j (mem_insert_of_mem hj)).removeRow h0 ht _
    refine ⟨t', h2, h3, ?_⟩
    have h5 := mean_removeRow h0 ht h1 hA hA' (nested i (mem_insert_self i N))
      (S := N ∪ K) (by simp [hi, hd.1])
    rw [insert_union, card_insert_of_notMem hi, pow_succ]
    linarith

end NestedHalves
