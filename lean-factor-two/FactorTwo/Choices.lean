module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Independent choices

The rows are the elements of `R`, and row `i` has the labels `L i` with probabilities `p i`.
`mean p f` is the mean of `f x` if one label `x i` is chosen in every row, independently.
`avoid c A x` is the product of the factors `1 - c i j (x i) (x j)` over the pairs of rows in `A`.
-/

@[expose] public section

namespace FactorTwo

open Finset Function

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ i, Fintype (L i)]
  {p : ∀ i, L i → ℝ}

/-- The mean over independent choices. -/
noncomputable def mean (p : ∀ i, L i → ℝ) (f : (∀ i, L i) → ℝ) : ℝ :=
  ∑ x, (∏ i, p i (x i)) * f x

theorem mean_const (h1 : ∀ i, ∑ a, p i a = 1) (t : ℝ) : mean p (fun _ ↦ t) = t := by
  rw [mean, ← sum_mul, ← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [h1]

/-- Choose the label of row `i` once more. -/
theorem mean_resample (h1 : ∀ i, ∑ a, p i a = 1) (i : R) (f : (∀ i, L i) → ℝ) :
    mean p f = mean p fun x ↦ ∑ a, p i a * f (update x i a) := by
  let e : (∀ i, L i) × L i → (∀ i, L i) × L i := fun z ↦ (update z.1 i z.2, z.1 i)
  have he : Involutive e := fun z ↦ by simp [e]
  have h := Equiv.sum_comp he.toPerm fun z ↦ (∏ j, p j (z.1 j)) * p i z.2 * f z.1
  have h2 (z : (∀ i, L i) × L i) : (∏ j, p j ((e z).1 j)) * p i (e z).2 =
      (∏ j, p j (z.1 j)) * p i z.2 := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j ↦ p j (z.1 j)) (mem_univ i)]
    have h3 : ∏ j ∈ univ.erase i, p j ((e z).1 j) = ∏ j ∈ univ.erase i, p j (z.1 j) :=
      prod_congr rfl fun j hj ↦ by simp [e, update_of_ne (ne_of_mem_erase hj)]
    rw [h3]
    simp only [e, update_self]
    ring
  simp only [Involutive.coe_toPerm, h2] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  unfold mean
  calc ∑ x, (∏ j, p j (x j)) * f x = ∑ x, ∑ a, (∏ j, p j (x j)) * p i a * f x := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_mul, ← mul_sum, h1, mul_one]
    _ = _ := by
        rw [← h]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun a _ ↦ mul_assoc _ _ _

theorem mean_mul_left (t : ℝ) (f : (∀ i, L i) → ℝ) :
    mean p (fun x ↦ t * f x) = t * mean p f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Choices in disjoint sets of rows are independent. -/
theorem mean_mul (h1 : ∀ i, ∑ a, p i a = 1) {A : Finset R} {f : (∀ i, L i) → ℝ}
    (hf : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y) (B : Finset R) :
    ∀ g : (∀ i, L i) → ℝ, Disjoint A B → (∀ x y, (∀ i ∈ B, x i = y i) → g x = g y) →
      mean p (fun x ↦ f x * g x) = mean p f * mean p g := by
  induction B using Finset.induction_on with
  | empty =>
    intro g _ hg
    rcases isEmpty_or_nonempty (∀ i, L i) with h | ⟨⟨y⟩⟩
    · simp [mean]
    · have hg' : g = fun _ ↦ g y := funext fun x ↦ hg x y (by simp)
      rw [hg', mean_const h1, mul_comm, ← mean_mul_left]
      simp only [mul_comm]
  | insert i B hi ih =>
    intro g hAB hg
    rw [disjoint_insert_right] at hAB
    rw [mean_resample h1 i, mean_resample h1 i g, ← ih _ hAB.2 fun x y h ↦ ?_]
    · congr 1
      ext x
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [hf (update x i a) x fun j hj ↦ update_of_ne (ne_of_mem_of_not_mem hj hAB.1) _ _]
      ring
    · refine sum_congr rfl fun a _ ↦ congrArg _ (hg _ _ fun j hj ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp
      · rw [update_of_ne hji, update_of_ne hji, h j (mem_of_mem_insert_of_ne hj hji)]

theorem mean_one_row (h1 : ∀ i, ∑ a, p i a = 1) (i : R) (f : L i → ℝ) :
    mean p (fun x ↦ f (x i)) = ∑ a, p i a * f a := by
  rw [mean_resample h1 i]
  simp only [update_self, mean_const h1]

theorem mean_two_rows (h1 : ∀ i, ∑ a, p i a = 1) {i j : R} (hij : i ≠ j) (f : L i → L j → ℝ) :
    mean p (fun x ↦ f (x i) (x j)) = ∑ a, p i a * ∑ b, p j b * f a b := by
  rw [mean_resample h1 j]
  simp only [update_self, update_of_ne hij]
  exact mean_one_row h1 i fun a ↦ ∑ b, p j b * f a b

/-- Fix the label of row `i`. -/
theorem mean_update (h1 : ∀ i, ∑ a, p i a = 1) [∀ i, DecidableEq (L i)] (i : R) (v : L i)
    (f : (∀ i, L i) → ℝ) : mean p (fun x ↦ f (update x i v)) =
      ∑ x with x i = v, (∏ j ∈ univ.erase i, p j (x j)) * f x := by
  have h (F : (∀ i, L i) → ℝ) : ∑ x, F x = ∑ x with x i = v, ∑ a, F (update x i a) := by
    rw [← sum_product' (f := fun x a ↦ F (update x i a))]
    refine sum_nbij' (fun x ↦ (update x i v, x i)) (fun z ↦ update z.1 i z.2) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rintro ⟨x, a⟩ hx
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx
      simp [← hx]
    · simp
  rw [mean, h]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' : update x i v = x := by rw [← (mem_filter.mp hx).2, update_eq_self]
  have h2 (a : L i) : ∏ j, p j (update x i a j) = p i a * ∏ j ∈ univ.erase i, p j (x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
  simp only [h2, update_idem, hx', ← sum_mul, h1, one_mul]

/-! ### Conflicts -/

variable {c : ∀ i j, L i → L j → ℝ}

/-- The factors `1 - c` for all pairs of rows in `A`. -/
noncomputable def avoid (c : ∀ i j, L i → L j → ℝ) (A : Finset R) (x : ∀ i, L i) : ℝ :=
  ∏ i ∈ A, ∏ j ∈ A, if i < j then 1 - c i j (x i) (x j) else 1

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem avoid_congr {A : Finset R} (x y : ∀ i, L i) (h : ∀ i ∈ A, x i = y i) :
    avoid c A x = avoid c A y :=
  prod_congr rfl fun i hi ↦ prod_congr rfl fun j hj ↦ by rw [h i hi, h j hj]

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem avoid_insert (symm : ∀ i j a b, c i j a b = c j i b a) {A : Finset R} {i : R} (hi : i ∉ A)
    (x : ∀ i, L i) :
    avoid c (insert i A) x = (∏ j ∈ A, (1 - c i j (x i) (x j))) * avoid c A x := by
  unfold avoid
  rw [prod_insert hi, prod_insert hi]
  simp only [lt_irrefl, ite_false, one_mul]
  rw [prod_congr rfl fun j _ ↦ prod_insert hi, prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hj hi) with h | h
  · simp [h, h.not_gt, symm i j]
  · simp [h, h.not_gt]

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem avoid_union (symm : ∀ i j a b, c i j a b = c j i b a) {A : Finset R} (x : ∀ i, L i)
    (B : Finset R) : Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, ∀ a b, c i j a b = 0) →
      avoid c (A ∪ B) x = avoid c A x * avoid c B x := by
  induction B using Finset.induction_on with
  | empty => simp [avoid]
  | insert i B hi ih =>
    intro hAB h
    rw [disjoint_insert_right] at hAB
    rw [union_insert, avoid_insert symm (by simp [hi, hAB.1]), avoid_insert symm hi,
      ih hAB.2 fun j hj k hk ↦ h j hj k (mem_insert_of_mem hk), prod_union hAB.2,
      prod_eq_one fun j hj ↦ by rw [symm, h j hj i (mem_insert_self i B), sub_zero]]
    ring

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem avoid_singleton (i : R) (x : ∀ i, L i) : avoid c {i} x = 1 := by simp [avoid]

end FactorTwo
