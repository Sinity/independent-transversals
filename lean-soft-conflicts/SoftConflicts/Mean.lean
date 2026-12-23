module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

/-!
# Weights of choices, and removing a row

`Sys R V` is a system of conflicts with values in `[0, 1]` between labels `V` of rows `R`, in which
every label has load at most `1 / 2`. `weight c u S x` is the product of `1 - u * c` over the pairs
of rows in `S`, and `mean c u S` its mean over all choices `x`. Removing one row from `S` changes
the mean by a factor of at most `1 + u`.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators

variable {R V : Type*} [Fintype R] [LinearOrder R] [Fintype V] [Nonempty V]

/-- Conflicts with values in `[0, 1]` and loads at most `1 / 2`. -/
structure Sys (R V : Type*) [Fintype R] [Fintype V] where
  c : R → R → V → V → ℝ
  symm : ∀ i j a b, c i j a b = c j i b a
  diag : ∀ i a b, c i i a b = 0
  nonneg : ∀ i j a b, 0 ≤ c i j a b
  le_one : ∀ i j a b, c i j a b ≤ 1
  load_le : ∀ i a, ∑ j, 𝔼 b, c i j a b ≤ 1 / 2

/-! ### Means over choices -/

omit [Nonempty V] in
/-- Averaging over the label of the row `k` first. -/
theorem expect_update (k : R) (g : (R → V) → ℝ) :
    𝔼 x, 𝔼 a, g (Function.update x k a) = 𝔼 x, g x := by
  let e := (Equiv.funSplitAt k V).symm
  have hu (p : V × ({j // j ≠ k} → V)) (a : V) :
      Function.update (e p) k a = e (a, p.2) := by
    ext j
    by_cases h : j = k
    · subst h; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (R → V) := ⟨fun x => hV.false (x k)⟩
    simp
  calc 𝔼 x, 𝔼 a, g (Function.update x k a)
      = 𝔼 p : V × ({j // j ≠ k} → V), 𝔼 a, g (e (a, p.2)) := by
        rw [← Fintype.expect_equiv e (fun p => 𝔼 a, g (Function.update (e p) k a)) _ fun _ => rfl]
        simp only [hu]
    _ = 𝔼 p : V × ({j // j ≠ k} → V), g (e p) := by
        rw [← univ_product_univ, expect_product, expect_product]
        simp only [expect_const univ_nonempty]
        exact expect_comm _ _ _
    _ = 𝔼 x, g x := Fintype.expect_equiv e _ _ fun _ => rfl

omit [Nonempty V] in
/-- The label of the row `k` is independent of the other labels. -/
theorem expect_split (k : R) (f : V → (R → V) → ℝ)
    (hf : ∀ a b x, f a (Function.update x k b) = f a x) :
    𝔼 x : R → V, f (x k) x = 𝔼 a, 𝔼 x, f a x := by
  rw [← expect_update k, expect_comm]
  simp [hf]

/-! ### Products over a set of rows -/

/-- The product of `1 - u * c` over the pairs of rows in `S`. -/
def weight (c : R → R → V → V → ℝ) (u : ℝ) (S : Finset R) (x : R → V) : ℝ :=
  ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), (1 - u * c p.1 p.2 (x p.1) (x p.2))

/-- The mean of `weight` over all choices. -/
noncomputable def mean (c : R → R → V → V → ℝ) (u : ℝ) (S : Finset R) : ℝ :=
  𝔼 x, weight c u S x

section
variable {c : R → R → V → V → ℝ} {u : ℝ}

omit [Fintype R] [Fintype V] [Nonempty V] in
theorem weight_insert (hs : ∀ i j a b, c i j a b = c j i b a) {k : R} {S : Finset R} (hk : k ∉ S)
    (x : R → V) :
    weight c u (insert k S) x = weight c u S x * ∏ j ∈ S, (1 - u * c k j (x k) (x j)) := by
  have hne : ∀ j ∈ S, j ≠ k := fun j hj h => hk (h ▸ hj)
  have h1 : ∏ j ∈ S, (1 - u * c k j (x k) (x j)) =
      (∏ j ∈ S, if k < j then 1 - u * c k j (x k) (x j) else 1) *
        ∏ j ∈ S, if j < k then 1 - u * c j k (x j) (x k) else 1 := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (hne j hj) with h | h
    · simp [h, h.not_gt, hs k j]
    · simp [h, h.not_gt]
  unfold weight
  simp only [prod_filter, prod_product, prod_insert hk, lt_irrefl, ite_false, one_mul,
    prod_mul_distrib]
  rw [h1]
  ring

omit [Fintype R] [Fintype V] [Nonempty V] in
theorem weight_empty (x : R → V) : weight c u ∅ x = 1 := by simp [weight]

omit [Fintype R] [Fintype V] [Nonempty V] in
theorem weight_update {k : R} {S : Finset R} (hk : k ∉ S) (x : R → V) (a : V) :
    weight c u S (Function.update x k a) = weight c u S x := by
  unfold weight
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨⟨h1, h2⟩, -⟩ := by simpa using hp
  rw [Function.update_of_ne (ne_of_mem_of_not_mem h1 hk),
    Function.update_of_ne (ne_of_mem_of_not_mem h2 hk)]

theorem mean_empty : mean c u ∅ = 1 := by simp [mean, weight_empty, expect_const univ_nonempty]

end

/-! ### Elementary products -/

theorem one_sub_sum_le_prod {ι : Type*} (T : Finset ι) (v : ι → ℝ) (h0 : ∀ i ∈ T, 0 ≤ v i)
    (h1 : ∀ i ∈ T, v i ≤ 1) : 1 - ∑ i ∈ T, v i ≤ ∏ i ∈ T, (1 - v i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h := ih (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h1 j (mem_insert_of_mem hj)
    have a0 := h0 i (mem_insert_self i T)
    have a1 := h1 i (mem_insert_self i T)
    have s0 : 0 ≤ ∑ j ∈ T, v j := sum_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a1), mul_nonneg a0 s0]

/-! ### Removing a row -/

/-- The load of the label `a` of the row `i` from the row `j`. -/
noncomputable def part (c : R → R → V → V → ℝ) (i j : R) (a : V) : ℝ := 𝔼 b, c i j a b


namespace Sys

variable (Q : Sys R V) {u : ℝ}

omit [LinearOrder R] [Nonempty V] in
theorem part_nonneg (i j : R) (a : V) : 0 ≤ part Q.c i j a :=
  expect_nonneg fun _ _ => Q.nonneg _ _ _ _

omit [LinearOrder R] [Nonempty V] in
theorem sum_part_le (i : R) (a : V) (S : Finset R) : ∑ j ∈ S, part Q.c i j a ≤ 1 / 2 :=
  (sum_le_univ_sum_of_nonneg fun j => Q.part_nonneg i j a).trans (Q.load_le i a)

omit [LinearOrder R] [Nonempty V] in
theorem factor_nonneg (h1 : u ≤ 1) (i j : R) (a b : V) : 0 ≤ 1 - u * Q.c i j a b := by
  have := Q.nonneg i j a b
  have := Q.le_one i j a b
  nlinarith

omit [LinearOrder R] [Nonempty V] in
theorem factor_le (h0 : 0 ≤ u) (i j : R) (a b : V) : 1 - u * Q.c i j a b ≤ 1 := by
  have := mul_nonneg h0 (Q.nonneg i j a b)
  linarith

omit [Nonempty V] in
theorem weight_nonneg (h1 : u ≤ 1) (S : Finset R) (x : R → V) : 0 ≤ weight Q.c u S x :=
  prod_nonneg fun _ _ => Q.factor_nonneg h1 _ _ _ _

omit [Nonempty V] in
theorem weight_insert_le (h0 : 0 ≤ u) (h1 : u ≤ 1) {k : R} {S : Finset R} (hk : k ∉ S)
    (x : R → V) : weight Q.c u (insert k S) x ≤ weight Q.c u S x := by
  rw [weight_insert Q.symm hk]
  exact mul_le_of_le_one_right (Q.weight_nonneg h1 S x)
    (prod_le_one₀ (fun _ _ => Q.factor_nonneg h1 _ _ _ _) fun _ _ => Q.factor_le h0 _ _ _ _)

omit [Nonempty V] in
theorem mean_nonneg (h1 : u ≤ 1) (S : Finset R) : 0 ≤ mean Q.c u S :=
  expect_nonneg fun x _ => Q.weight_nonneg h1 S x

omit [Nonempty V] in
/-- A function of the label of `k` times a weight without `k`. -/
theorem expect_label {k : R} {S : Finset R} (hk : k ∉ S) (f : V → ℝ) :
    𝔼 x : R → V, f (x k) * weight Q.c u S x = (𝔼 a, f a) * mean Q.c u S := by
  rw [expect_split k (fun a x => f a * weight Q.c u S x) fun a b x => by
    simp only [weight_update hk]]
  simp only [← mul_expect, ← expect_mul, mean]

/-- The means of a nonnegative function of one label under the weights of the rows `insert k S`,
compared with the uniform mean. -/
theorem expect_label_bounds (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (S : Finset R) :
    ∀ k ∉ S, (∀ f : V → ℝ, (∀ a, 0 ≤ f a) →
      (1 - u * (1 + u) / 2) * (𝔼 a, f a) * mean Q.c u S ≤
          𝔼 x : R → V, f (x k) * weight Q.c u (insert k S) x ∧
        𝔼 x : R → V, f (x k) * weight Q.c u (insert k S) x ≤ (𝔼 a, f a) * mean Q.c u S) ∧
      mean Q.c u (insert k S) ≤ mean Q.c u S ∧
      mean Q.c u S ≤ (1 + u) * mean Q.c u (insert k S) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  intro k hk
  have hu1 : u ≤ 1 := by linarith
  have hF := Q.mean_nonneg hu1 S
  have first : ∀ f : V → ℝ, (∀ a, 0 ≤ f a) →
      (1 - u * (1 + u) / 2) * (𝔼 a, f a) * mean Q.c u S ≤
          𝔼 x : R → V, f (x k) * weight Q.c u (insert k S) x ∧
        𝔼 x : R → V, f (x k) * weight Q.c u (insert k S) x ≤ (𝔼 a, f a) * mean Q.c u S := by
    intro f hf
    constructor
    · -- the conflicts of `k` with the other rows
      have cross : ∀ j ∈ S, 𝔼 x : R → V, f (x k) * Q.c k j (x k) (x j) * weight Q.c u S x ≤
          (1 + u) * (𝔼 a, f a * part Q.c k j a) * mean Q.c u S := by
        intro j hj
        have hkj : j ≠ k := fun h => hk (h ▸ hj)
        obtain ⟨hb, -, hm⟩ := ih (S.erase j) (erase_ssubset hj) j (notMem_erase j S)
        rw [insert_erase hj] at hb hm
        rw [expect_split k (fun a x => f a * Q.c k j a (x j) * weight Q.c u S x) fun a b x => by
          simp only [weight_update hk, Function.update_of_ne hkj]]
        calc 𝔼 a, 𝔼 x : R → V, f a * Q.c k j a (x j) * weight Q.c u S x
            ≤ 𝔼 a, f a * part Q.c k j a * ((1 + u) * mean Q.c u S) := by
              refine expect_le_expect fun a _ => ?_
              have := (hb (Q.c k j a) fun b => Q.nonneg _ _ _ _).2
              simp only [mul_assoc, ← mul_expect]
              refine mul_le_mul_of_nonneg_left (this.trans ?_) (hf a)
              exact mul_le_mul_of_nonneg_left hm (Q.part_nonneg k j a)
          _ = _ := by rw [← expect_mul]; ring
      have low : ∀ x : R → V, f (x k) * weight Q.c u S x -
          u * ∑ j ∈ S, f (x k) * Q.c k j (x k) (x j) * weight Q.c u S x ≤
            f (x k) * weight Q.c u (insert k S) x := by
        intro x
        rw [weight_insert Q.symm hk]
        have h := one_sub_sum_le_prod S (fun j => u * Q.c k j (x k) (x j))
          (fun j _ => mul_nonneg h0 (Q.nonneg _ _ _ _))
          (fun j _ => by linarith [Q.factor_nonneg hu1 k j (x k) (x j)])
        have h' := mul_le_mul_of_nonneg_left h
          (mul_nonneg (hf (x k)) (Q.weight_nonneg hu1 S x))
        calc _ = f (x k) * weight Q.c u S x * (1 - ∑ j ∈ S, u * Q.c k j (x k) (x j)) := by
              rw [mul_sub, mul_one, mul_sum, mul_sum]
              congr 1
              exact sum_congr rfl fun j _ => by ring
          _ ≤ _ := h'
          _ = _ := by ring
      have tot : ∑ j ∈ S, (𝔼 a, f a * part Q.c k j a) ≤ (𝔼 a, f a) * (1 / 2) := by
        rw [← expect_sum_comm, expect_mul]
        refine expect_le_expect fun a _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Q.sum_part_le k a S) (hf a)
      calc (1 - u * (1 + u) / 2) * (𝔼 a, f a) * mean Q.c u S
          = (𝔼 a, f a) * mean Q.c u S - u * ((1 + u) * ((𝔼 a, f a) * (1 / 2)) * mean Q.c u S) := by
            ring
        _ ≤ (𝔼 a, f a) * mean Q.c u S -
            u * ((1 + u) * (∑ j ∈ S, (𝔼 a, f a * part Q.c k j a)) * mean Q.c u S) := by gcongr
        _ ≤ (𝔼 a, f a) * mean Q.c u S -
            u * ∑ j ∈ S, 𝔼 x : R → V, f (x k) * Q.c k j (x k) (x j) * weight Q.c u S x := by
            rw [mul_sum, sum_mul]
            gcongr with j hj
            exact cross j hj
        _ = 𝔼 x : R → V, (f (x k) * weight Q.c u S x -
            u * ∑ j ∈ S, f (x k) * Q.c k j (x k) (x j) * weight Q.c u S x) := by
            rw [expect_sub_distrib, Q.expect_label hk, ← mul_expect, expect_sum_comm]
        _ ≤ _ := expect_le_expect fun x _ => low x
    · rw [← Q.expect_label hk]
      exact expect_le_expect fun x _ =>
        mul_le_mul_of_nonneg_left (Q.weight_insert_le h0 hu1 hk x) (hf _)
  refine ⟨first, expect_le_expect fun x _ => Q.weight_insert_le h0 hu1 hk x, ?_⟩
  have h := (first (fun _ => 1) fun _ => zero_le_one).1
  simp only [expect_const univ_nonempty, one_mul, mul_one] at h
  change _ ≤ mean Q.c u (insert k S) at h
  have h2 : 1 ≤ (1 + u) * (1 - u * (1 + u) / 2) := by nlinarith [mul_nonneg h0 h0]
  calc mean Q.c u S ≤ (1 + u) * (1 - u * (1 + u) / 2) * mean Q.c u S := le_mul_of_one_le_left hF h2
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by linarith)

theorem mean_pos (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (S : Finset R) : 0 < mean Q.c u S := by
  induction S using Finset.induction_on with
  | empty => rw [mean_empty]; exact one_pos
  | insert k S hk ih =>
    have := (Q.expect_label_bounds h0 h1 S k hk).2.2
    exact pos_of_mul_pos_right (ih.trans_le this) (by linarith)

/-- The mean of a nonnegative function of one label under the weights of `S`. -/
theorem label_le (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) {S : Finset R} {k : R} (hk : k ∈ S) {f : V → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    𝔼 x : R → V, f (x k) * weight Q.c u S x ≤ (1 + u) * (𝔼 a, f a) * mean Q.c u S := by
  obtain ⟨hb, -, hm⟩ := Q.expect_label_bounds h0 h1 (S.erase k) k (notMem_erase k S)
  rw [insert_erase hk] at hb hm
  refine (hb f hf).2.trans ?_
  have := mul_le_mul_of_nonneg_left hm (expect_nonneg fun a (_ : a ∈ univ) => hf a)
  linarith

theorem le_label (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) {S : Finset R} {k : R} (hk : k ∈ S) {f : V → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    (1 - u * (1 + u) / 2) * (𝔼 a, f a) * mean Q.c u S ≤
      𝔼 x : R → V, f (x k) * weight Q.c u S x := by
  obtain ⟨hb, hm, -⟩ := Q.expect_label_bounds h0 h1 (S.erase k) k (notMem_erase k S)
  rw [insert_erase hk] at hb hm
  refine le_trans ?_ (hb f hf).1
  have h2 : 0 ≤ 1 - u * (1 + u) / 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg h2 (expect_nonneg fun a _ => hf a))

/-- The mean of a product of nonnegative functions of two labels. -/
theorem two_labels_le (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) {S : Finset R} {k l : R} (hk : k ∈ S)
    (hl : l ∈ S) (hkl : k ≠ l) {f g : V → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    𝔼 x : R → V, f (x k) * g (x l) * weight Q.c u S x ≤
      (1 + u) ^ 2 * ((𝔼 a, f a) * 𝔼 a, g a) * mean Q.c u S := by
  have hu1 : u ≤ 1 := by linarith
  have hm := (Q.expect_label_bounds h0 h1 (S.erase k) k (notMem_erase k S)).2.2
  rw [insert_erase hk] at hm
  have hl' : l ∈ S.erase k := mem_erase.mpr ⟨hkl.symm, hl⟩
  have hf' : 0 ≤ 𝔼 a, f a := expect_nonneg fun a _ => hf a
  have hg' : 0 ≤ 𝔼 a, g a := expect_nonneg fun a _ => hg a
  calc 𝔼 x : R → V, f (x k) * g (x l) * weight Q.c u S x
      ≤ 𝔼 x : R → V, f (x k) * (g (x l) * weight Q.c u (S.erase k) x) := by
        refine expect_le_expect fun x _ => ?_
        have := Q.weight_insert_le h0 hu1 (notMem_erase k S) x
        rw [insert_erase hk] at this
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left this (mul_nonneg (hf _) (hg _))
    _ = (𝔼 a, f a) * 𝔼 x : R → V, g (x l) * weight Q.c u (S.erase k) x := by
        rw [expect_split k (fun a x => f a * (g (x l) * weight Q.c u (S.erase k) x))
          fun a b x => by simp only
            [weight_update (notMem_erase k S), Function.update_of_ne hkl.symm]]
        simp only [← mul_expect, ← expect_mul]
    _ ≤ (𝔼 a, f a) * ((1 + u) * (𝔼 a, g a) * ((1 + u) * mean Q.c u S)) := by
        refine mul_le_mul_of_nonneg_left ((Q.label_le h0 h1 hl' hg).trans ?_) hf'
        exact mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith) hg')
    _ = _ := by ring

end Sys

end SoftConflicts
