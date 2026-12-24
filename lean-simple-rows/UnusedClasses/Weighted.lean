module

public import NestedHalves.RemoveRow

/-!
# Factors for the labels

`weighted w t b S` is the mean of `free t S` with an additional factor `b v` for every chosen label
`v` of the rows in `S`. The label of one row can be chosen last (`weighted_insert`).
-/

@[expose] public noncomputable section
open Finset NestedHalves
open Transversals (pairProduct pairProduct_insert)
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {S : Finset R}

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem one_sub_sum_le_prod {S : Finset R} {f : R → ℝ} (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (f1 i))
    have h2 := mul_nonneg (f0 i) (sum_nonneg fun j (_ : j ∈ S) => f0 j)
    linarith

/-- The mean of `free t S` with the factors `b` for the labels of the rows in `S`. -/
def weighted (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (b : (Σ r, L r) → ℝ)
    (S : Finset R) : ℝ :=
  mean w fun x => (∏ j ∈ S, b ⟨j, x j⟩) * free t S x

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem free_insert_update (symm : ∀ u v, t u v = t v u) {i : R} (hi : i ∉ S) (x : ∀ r, L r)
    (a : L i) : free t (insert i S) (Function.update x i a) =
      (∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩)) * free t S x := by
  have ne : ∀ j ∈ S, j ≠ i := fun j hj h => hi (h ▸ hj)
  unfold free
  rw [pairProduct_insert _ _ (fun _ _ => by rw [symm]) hi]
  congr 1
  · exact prod_congr rfl fun j hj => by
      rw [Function.update_self, Function.update_of_ne (ne j hj)]
  · exact prod_congr rfl fun j hj => prod_congr rfl fun k hk => by
      dsimp only
      rw [Function.update_of_ne (ne j hj), Function.update_of_ne (ne k (mem_filter.mp hk).1)]

/-- Choose the label of row `i` last, for fixed labels in the other rows. -/
theorem weighted_insert' (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t)
    (b : (Σ r, L r) → ℝ) {i : R} (hi : i ∉ S) :
    weighted w t b (insert i S) = mean w fun x =>
      (∑ a, w ⟨i, a⟩ * (b ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩))) *
        ((∏ j ∈ S, b ⟨j, x j⟩) * free t S x) := by
  unfold weighted
  rw [← mean_update h1 i]
  congr 1
  ext x
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have e : ∏ j ∈ S, b ⟨j, Function.update x i a j⟩ = ∏ j ∈ S, b ⟨j, x j⟩ :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  rw [prod_insert hi, Function.update_self, e, free_insert_update ht.symm hi]
  ring

/-- Choose the label of row `i` last. -/
theorem weighted_insert (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t)
    (b : (Σ r, L r) → ℝ) {i : R} (hi : i ∉ S) :
    weighted w t b (insert i S) =
      ∑ a, w ⟨i, a⟩ * (b ⟨i, a⟩ * weighted w t (fun v => b v * (1 - t ⟨i, a⟩ v)) S) := by
  rw [weighted_insert' h1 ht b hi]
  simp only [weighted, ← mean_const_mul]
  unfold mean
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  dsimp only
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib]
  ring

theorem weighted_congr {b b' : (Σ r, L r) → ℝ} (h : ∀ v, v.1 ∈ S → b v = b' v) :
    weighted w t b S = weighted w t b' S := by
  unfold weighted
  congr 1
  ext x
  rw [prod_congr rfl fun j hj => h ⟨j, x j⟩ hj]

theorem mean_one (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) : mean w (fun _ => 1) = 1 := by
  simp only [mean, mul_one]
  rw [← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) fun (r : R) (a : L r) => w ⟨r, a⟩]
  exact prod_eq_one fun r _ => h1 r

theorem weighted_empty (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (b : (Σ r, L r) → ℝ) :
    weighted w t b ∅ = 1 := by
  simp [weighted, free, pairProduct, mean_one h1]

/-- The weight of the conflicts of `u` with the labels of row `j`. -/
def load (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (u : Σ r, L r) (j : R) : ℝ :=
  ∑ a, w ⟨j, a⟩ * t u ⟨j, a⟩

variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t)
include h0 ht

omit [LinearOrder R] in
theorem load_nonneg (u : Σ r, L r) (j : R) : 0 ≤ load w t u j :=
  sum_nonneg fun _ _ => mul_nonneg (h0 _) (ht.nonneg _ _)

omit [LinearOrder R] in
theorem sum_load_le (u : Σ r, L r) (T : Finset R) : ∑ j ∈ T, load w t u j ≤ 1 / 2 := by
  refine (sum_le_univ_sum_of_nonneg fun j => load_nonneg h0 ht u j).trans ?_
  have h := ht.degree u
  rwa [Fintype.sum_sigma] at h

omit [LinearOrder R] in
theorem load_le (u : Σ r, L r) (j : R) : load w t u j ≤ 1 / 2 := by
  simpa using sum_load_le h0 ht u {j}

theorem weighted_nonneg {b : (Σ r, L r) → ℝ} (hb : ∀ v, 0 ≤ b v) : 0 ≤ weighted w t b S :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => h0 _)
    (mul_nonneg (prod_nonneg fun _ _ => hb _) (free_nonneg ht S x))

end UnusedClasses
