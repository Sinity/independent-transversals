module

public import SoftConflicts.Second
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The third order

`abs_rest_sub_le`: for two systems, the difference of `log (mean c u univ) - second c u` is at most
`2.6 * u ^ 3` times the mean difference of the conflicts. For this the derivative of the logarithm
along the segment between the systems is compared with that of `second`: the weight of a pair of
labels, relative to the mean, differs from `density` by at most `2.6 * u ^ 2`.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators

variable {R V : Type*} [Fintype R] [LinearOrder R] [Fintype V] [Nonempty V]

/-! ### Products to the second order -/

theorem mul_one_sub_le {x s e v : ℝ} (hx : x ≤ 1 - s + e) (he : 0 ≤ e) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    x * (1 - v) ≤ 1 - (s + v) + (e + v * s) := by
  nlinarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h1), mul_nonneg h0 he]

/-- Bonferroni's inequality for pairs of factors. -/
theorem prod_le_second {ι : Type*} [DecidableEq ι] (T : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha1 : ∀ i, a i ≤ 1) (hb1 : ∀ i, b i ≤ 1) :
    ∏ i ∈ T, (1 - a i) * (1 - b i) ≤ 1 - ∑ i ∈ T, (a i + b i) +
      (∑ i ∈ T, ((∑ j ∈ T.erase i, (a i + b i) * (a j + b j)) + 2 * (a i * b i))) / 2 := by
  have sq : ∀ T : Finset ι,
      ∑ i ∈ T, ((∑ j ∈ T.erase i, (a i + b i) * (a j + b j)) + 2 * (a i * b i)) =
        (∑ i ∈ T, (a i + b i)) ^ 2 - ∑ i ∈ T, (a i ^ 2 + b i ^ 2) := by
    intro T
    rw [pow_two, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, ← add_sum_erase T _ hi]
    ring
  have nonneg : ∀ T : Finset ι, 0 ≤ (∑ i ∈ T, (a i + b i)) ^ 2 - ∑ i ∈ T, (a i ^ 2 + b i ^ 2) := by
    intro T
    rw [← sq]
    exact sum_nonneg fun i _ => add_nonneg
      (sum_nonneg fun j _ => mul_nonneg (add_nonneg (ha i) (hb i)) (add_nonneg (ha j) (hb j)))
      (mul_nonneg zero_le_two (mul_nonneg (ha i) (hb i)))
  rw [sq]
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have s0 : 0 ≤ ∑ j ∈ T, (a j + b j) := sum_nonneg fun j _ => add_nonneg (ha j) (hb j)
    have h1 := mul_one_sub_le ih (by linarith [nonneg T]) (ha i) (ha1 i)
    have h2 := mul_one_sub_le h1 (by linarith [nonneg T, mul_nonneg (ha i) s0]) (hb i) (hb1 i)
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    calc _ = (∏ j ∈ T, (1 - a j) * (1 - b j)) * (1 - a i) * (1 - b i) := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-! ### The weight of a pair of labels -/

/-- The mean weight if the rows `i` and `j` have the labels `a` and `b`, without the factor of the
pair `i`, `j`. -/
noncomputable def pairWeight (c : R → R → V → V → ℝ) (u : ℝ) (i j : R) (a b : V) : ℝ :=
  𝔼 x : R → V, (∏ k ∈ univ \ {i, j}, (1 - u * c i k a (x k)) * (1 - u * c j k b (x k))) *
    weight c u (univ \ {i, j}) x

/-- The load of two labels from the other rows. -/
noncomputable def rest (c : R → R → V → V → ℝ) (i j : R) (a b : V) : ℝ :=
  ∑ k ∈ univ \ {i, j}, (part c i k a + part c j k b)

omit [Nonempty V] in
theorem rest_eq {c : R → R → V → V → ℝ} (hd : ∀ i a b, c i i a b = 0) {i j : R} (hij : i ≠ j)
    (a b : V) :
    rest c i j a b = load c i a - part c i j a + (load c j b - part c j i b) := by
  have h : ∀ (i : R) (a : V), part c i i a = 0 := fun i a => by simp [part, hd]
  have e : ∀ f : R → ℝ, ∑ k ∈ univ \ {i, j}, f k = ∑ k, f k - (f i + f j) := fun f => by
    rw [← sum_pair hij, ← sum_sdiff (subset_univ {i, j})]
    ring
  simp only [rest, sum_add_distrib, e, load, h]
  ring

namespace Sys

variable (Q : Sys R V) {u : ℝ}

omit [Nonempty V] in
theorem rest_nonneg (i j : R) (a b : V) : 0 ≤ rest Q.c i j a b :=
  sum_nonneg fun _ _ => add_nonneg (Q.part_nonneg _ _ _) (Q.part_nonneg _ _ _)

omit [Nonempty V] in
theorem rest_le_one (i j : R) (a b : V) : rest Q.c i j a b ≤ 1 := by
  rw [rest, sum_add_distrib]
  linarith [Q.sum_part_le i a (univ \ {i, j}), Q.sum_part_le j b (univ \ {i, j})]

theorem pairWeight_bounds (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) (i j : R) (a b : V) :
    (1 - u * rest Q.c i j a b - u ^ 2 * rest Q.c i j a b) * mean Q.c u (univ \ {i, j}) ≤
        pairWeight Q.c u i j a b ∧
      pairWeight Q.c u i j a b ≤
        (1 - u * rest Q.c i j a b + 1.53 * u ^ 2 * rest Q.c i j a b) *
          mean Q.c u (univ \ {i, j}) := by
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ≤ 2 / 5 := by linarith
  have hm0 := Q.rest_nonneg i j a b
  have hm1 := Q.rest_le_one i j a b
  unfold pairWeight
  set m := rest Q.c i j a b with hm
  set S := univ \ {i, j}
  have hM := Q.mean_nonneg hu1 S
  let t : R → V → ℝ := fun k z => Q.c i k a z + Q.c j k b z
  have ht : ∀ k z, 0 ≤ t k z := fun k z => add_nonneg (Q.nonneg _ _ _ _) (Q.nonneg _ _ _ _)
  have et : ∀ k, 𝔼 z, t k z = part Q.c i k a + part Q.c j k b := fun k => by
    simp only [t, expect_add_distrib]; rfl
  have et0 : ∀ k, 0 ≤ 𝔼 z, t k z := fun k => expect_nonneg fun z _ => ht k z
  have esum : ∑ k ∈ S, 𝔼 z, t k z = m := by simp only [et]; rfl
  have hw := Q.weight_nonneg hu1 S
  -- the mean of the sum of the conflicts
  have first : 𝔼 x : R → V, (∑ k ∈ S, t k (x k)) * weight Q.c u S x =
      ∑ k ∈ S, 𝔼 x : R → V, t k (x k) * weight Q.c u S x := by
    simp only [sum_mul]
    exact expect_sum_comm _ _ _
  have firstUp : 𝔼 x : R → V, (∑ k ∈ S, t k (x k)) * weight Q.c u S x ≤
      (1 + u) * m * mean Q.c u S := by
    rw [first, ← esum, mul_sum, sum_mul]
    exact sum_le_sum fun k hk => Q.label_le h0 hu2 hk (ht k)
  have firstLow : (1 - u * (1 + u) / 2) * m * mean Q.c u S ≤
      𝔼 x : R → V, (∑ k ∈ S, t k (x k)) * weight Q.c u S x := by
    rw [first, ← esum, mul_sum, sum_mul]
    exact sum_le_sum fun k hk => Q.le_label h0 hu2 hk (ht k)
  constructor
  · calc _ = mean Q.c u S - u * ((1 + u) * m * mean Q.c u S) := by ring
      _ ≤ mean Q.c u S - u * 𝔼 x : R → V, (∑ k ∈ S, t k (x k)) * weight Q.c u S x := by
          gcongr
      _ = 𝔼 x : R → V, (1 - u * ∑ k ∈ S, t k (x k)) * weight Q.c u S x := by
          rw [mean, mul_expect, ← expect_sub_distrib]
          exact expect_congr rfl fun x _ => by ring
      _ ≤ _ := expect_le_expect fun x _ => by
          refine mul_le_mul_of_nonneg_right ?_ (hw x)
          have h2 := one_sub_sum_le_prod S (fun k => 1 - (1 - u * Q.c i k a (x k)) *
            (1 - u * Q.c j k b (x k)))
            (fun k _ => sub_nonneg.mpr ((mul_le_of_le_one_right (Q.factor_nonneg hu1 _ _ _ _)
              (Q.factor_le h0 _ _ _ _)).trans (Q.factor_le h0 _ _ _ _)))
            (fun k _ => by
              have := mul_nonneg (Q.factor_nonneg hu1 i k a (x k)) (Q.factor_nonneg hu1 j k b (x k))
              linarith)
          simp only [sub_sub_cancel] at h2
          refine le_trans ?_ h2
          rw [mul_sum]
          refine sub_le_sub_left (sum_le_sum fun k _ => ?_) 1
          have := mul_nonneg (mul_nonneg h0 (Q.nonneg i k a (x k)))
            (mul_nonneg h0 (Q.nonneg j k b (x k)))
          simp only [t]
          linarith
  · -- the products of two conflicts
    let p : R → V → ℝ := fun k z => Q.c i k a z * Q.c j k b z
    have second : 𝔼 x : R → V, (∑ k ∈ S, ((∑ l ∈ S.erase k, t k (x k) * t l (x l)) +
        2 * p k (x k))) * weight Q.c u S x ≤
          ((1 + u) ^ 2 + (1 + u)) * m * mean Q.c u S := by
      have e : 𝔼 x : R → V, (∑ k ∈ S, ((∑ l ∈ S.erase k, t k (x k) * t l (x l)) +
          2 * p k (x k))) * weight Q.c u S x =
          ∑ k ∈ S, ((∑ l ∈ S.erase k, 𝔼 x : R → V, t k (x k) * t l (x l) * weight Q.c u S x) +
            2 * 𝔼 x : R → V, p k (x k) * weight Q.c u S x) := by
        simp only [sum_mul, add_mul]
        rw [expect_sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [expect_add_distrib, expect_sum_comm, mul_expect]
        simp only [mul_assoc]
      rw [e]
      have two : ∀ k ∈ S, 2 * 𝔼 x : R → V, p k (x k) * weight Q.c u S x ≤
          (1 + u) * (𝔼 z, t k z) * mean Q.c u S := by
        intro k hk
        refine le_trans ?_ (Q.label_le h0 hu2 hk (ht k))
        rw [mul_expect]
        refine expect_le_expect fun x _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hw x)
        have a1 := Q.nonneg i k a (x k)
        have a2 := Q.le_one i k a (x k)
        have a3 := Q.nonneg j k b (x k)
        have a4 := Q.le_one j k b (x k)
        simp only [p, t]
        nlinarith
      have one : ∀ k ∈ S, ∑ l ∈ S.erase k, 𝔼 x : R → V, t k (x k) * t l (x l) * weight Q.c u S x ≤
          (1 + u) ^ 2 * (𝔼 z, t k z) * mean Q.c u S := by
        intro k hk
        calc _ ≤ ∑ l ∈ S.erase k, (1 + u) ^ 2 * ((𝔼 z, t k z) * 𝔼 z, t l z) * mean Q.c u S :=
              sum_le_sum fun l hl => Q.two_labels_le h0 hu2 hk (mem_of_mem_erase hl)
                (ne_of_mem_erase hl).symm (ht k) (ht l)
          _ = (1 + u) ^ 2 * ((𝔼 z, t k z) * ∑ l ∈ S.erase k, 𝔼 z, t l z) * mean Q.c u S := by
              rw [mul_sum, mul_sum, sum_mul]
          _ ≤ (1 + u) ^ 2 * ((𝔼 z, t k z) * 1) * mean Q.c u S := by
              have : ∑ l ∈ S.erase k, 𝔼 z, t l z ≤ 1 :=
                (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => et0 l).trans
                  (esum.trans_le hm1)
              have := et0 k
              gcongr
          _ = _ := by ring
      calc _ ≤ ∑ k ∈ S, ((1 + u) ^ 2 * (𝔼 z, t k z) * mean Q.c u S +
            (1 + u) * (𝔼 z, t k z) * mean Q.c u S) :=
            sum_le_sum fun k hk => add_le_add (one k hk) (two k hk)
        _ = _ := by
            rw [← esum, mul_sum, sum_mul]
            exact sum_congr rfl fun k _ => by ring
    calc _ ≤ 𝔼 x : R → V, (1 - u * ∑ k ∈ S, t k (x k) + u ^ 2 / 2 *
          ∑ k ∈ S, ((∑ l ∈ S.erase k, t k (x k) * t l (x l)) + 2 * p k (x k))) *
            weight Q.c u S x := expect_le_expect fun x _ => by
            refine mul_le_mul_of_nonneg_right ?_ (hw x)
            refine (prod_le_second S (fun k => u * Q.c i k a (x k)) (fun k => u * Q.c j k b (x k))
              (fun k => mul_nonneg h0 (Q.nonneg _ _ _ _))
              (fun k => mul_nonneg h0 (Q.nonneg _ _ _ _))
              (fun k => sub_nonneg.mp (Q.factor_nonneg hu1 _ _ _ _))
              (fun k => sub_nonneg.mp (Q.factor_nonneg hu1 _ _ _ _))).trans (le_of_eq ?_)
            simp only [mul_sum, sum_div, mul_add, t, p]
            congr 1
            refine sum_congr rfl fun k _ => ?_
            rw [add_div, sum_div]
            congr 1
            · exact sum_congr rfl fun l _ => by ring
            · ring
      _ = mean Q.c u S - u * (𝔼 x : R → V, (∑ k ∈ S, t k (x k)) * weight Q.c u S x) +
          u ^ 2 / 2 * 𝔼 x : R → V, (∑ k ∈ S, ((∑ l ∈ S.erase k, t k (x k) * t l (x l)) +
            2 * p k (x k))) * weight Q.c u S x := by
          rw [mean, mul_expect, mul_expect, ← expect_sub_distrib, ← expect_add_distrib]
          exact expect_congr rfl fun x _ => by ring
      _ ≤ mean Q.c u S - u * ((1 - u * (1 + u) / 2) * m * mean Q.c u S) +
          u ^ 2 / 2 * (((1 + u) ^ 2 + (1 + u)) * m * mean Q.c u S) := by gcongr
      _ = (1 - u * m + ((1 + u) + (1 + u) ^ 2 / 2) * u ^ 2 * m) * mean Q.c u S := by ring
      _ ≤ _ := by
          have : (1 + u) + (1 + u) ^ 2 / 2 ≤ 1.53 := by nlinarith
          gcongr

omit [Nonempty V] in
/-- The weight of all rows, with the factor of the pair `i`, `j` in front. -/
theorem weight_univ {i j : R} (hij : i ≠ j) (x : R → V) :
    weight Q.c u univ x = (1 - u * Q.c i j (x i) (x j)) *
      ((∏ k ∈ univ \ {i, j}, (1 - u * Q.c i k (x i) (x k)) * (1 - u * Q.c j k (x j) (x k))) *
        weight Q.c u (univ \ {i, j}) x) := by
  have hj : j ∉ univ \ {i, j} := by simp
  have hi : i ∉ insert j (univ \ {i, j}) := by simp [hij]
  have hu : univ = insert i (insert j (univ \ {i, j})) := by
    ext k
    simp only [mem_univ, mem_insert, mem_sdiff, mem_singleton, true_and, true_iff]
    tauto
  conv_lhs => rw [hu]
  rw [weight_insert Q.symm hi, weight_insert Q.symm hj, prod_insert hj, prod_mul_distrib]
  ring

omit [Nonempty V] in
/-- Averaging first over the rows other than `i` and `j`. -/
theorem expect_pair {i j : R} (hij : i ≠ j) (g : V → V → ℝ) :
    𝔼 x : R → V, g (x i) (x j) *
      ((∏ k ∈ univ \ {i, j}, (1 - u * Q.c i k (x i) (x k)) * (1 - u * Q.c j k (x j) (x k))) *
        weight Q.c u (univ \ {i, j}) x) = 𝔼 a, 𝔼 b, g a b * pairWeight Q.c u i j a b := by
  have ne : ∀ k ∈ univ \ {i, j}, k ≠ i ∧ k ≠ j := fun k hk => by simpa using hk
  unfold pairWeight
  rw [expect_split i (fun a x => g a (x j) *
      ((∏ k ∈ univ \ {i, j}, (1 - u * Q.c i k a (x k)) * (1 - u * Q.c j k (x j) (x k))) *
        weight Q.c u (univ \ {i, j}) x)) fun a b x => by
    rw [weight_update (by simp), Function.update_of_ne hij.symm]
    congr 2
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne k hk).1]]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_split j (fun b x => g a b *
      ((∏ k ∈ univ \ {i, j}, (1 - u * Q.c i k a (x k)) * (1 - u * Q.c j k b (x k))) *
        weight Q.c u (univ \ {i, j}) x)) fun a b x => by
    rw [weight_update (by simp)]
    congr 2
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne k hk).2]]
  simp only [← mul_expect]

omit [Nonempty V] in
/-- The mean over all rows, from the weights of the pairs of labels of `i` and `j`. -/
theorem mean_univ {i j : R} (hij : i ≠ j) :
    mean Q.c u univ = 𝔼 a, 𝔼 b, (1 - u * Q.c i j a b) * pairWeight Q.c u i j a b := by
  rw [← Q.expect_pair hij]
  exact expect_congr rfl fun x _ => Q.weight_univ hij x

end Sys

/-- The final estimate for one pair of labels. -/
theorem density_estimate {u m g x k : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hx1 : 1 - u * m - u ^ 2 * m ≤ x)
    (hx2 : x ≤ 1 - u * m + 1.53 * u ^ 2 * m) (hk1 : 1 - u * g - u ^ 2 * g ≤ k)
    (hk2 : k ≤ 1 - u * g + 1.53 * u ^ 2 * g) :
    |x - k * (1 + u * (g - m))| ≤ 2.6 * u ^ 2 * k := by
  have hw : 0 ≤ 1 + u * (g - m) := by nlinarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hk : 0.9899 ≤ k := by nlinarith
  have hgm : u * (g - m) ≤ 0.01 := by nlinarith
  have hgm' : -0.01 ≤ u * (g - m) := by nlinarith
  have a1 := mul_le_mul_of_nonneg_right hk1 hw
  have a2 := mul_le_mul_of_nonneg_right hk2 hw
  have hgg : 0 ≤ g * (1 - g) := mul_nonneg hg0 (by linarith)
  have hmg : 0 ≤ m * (1 - g) := mul_nonneg hm0 (by linarith)
  have hgm2 : 0 ≤ g * (1 - m) := mul_nonneg hg0 (by linarith)
  have hmm : 0 ≤ (1 - m) * (1 - g) := mul_nonneg (by linarith) (by linarith)
  have up : 1.53 * m + g * (1 + u * (g - m)) + g * (g - m) ≤ 2.57 := by
    nlinarith [mul_le_mul_of_nonneg_left hgm hg0]
  have low : m + 1.53 * g * (1 + u * (g - m)) + g * (m - g) ≤ 2.57 := by
    nlinarith [mul_le_mul_of_nonneg_left hgm hg0]
  have b1 := mul_le_mul_of_nonneg_left up hu2
  have b2 := mul_le_mul_of_nonneg_left low hu2
  have b3 := mul_le_mul_of_nonneg_left hk hu2
  rw [abs_le]
  constructor <;> nlinarith

namespace Sys

variable (Q : Sys R V) {u : ℝ}

/-- The weight of a pair of labels, relative to the mean, to the second order. -/
theorem abs_pairWeight_sub_le (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) {i j : R} (hij : i ≠ j) (a b : V) :
    |pairWeight Q.c u i j a b / mean Q.c u univ - density Q.c u i j a b| ≤ 2.6 * u ^ 2 := by
  have hu1 : u ≤ 1 := by linarith
  have hM := Q.mean_pos h0 (by linarith : u ≤ 2 / 5) (univ \ {i, j})
  have hU := Q.mean_pos h0 (by linarith : u ≤ 2 / 5) univ
  set M := mean Q.c u (univ \ {i, j})
  set g := 𝔼 a, 𝔼 b, rest Q.c i j a b + dens Q.c i j with hg
  have eg : g = (𝔼 a, load Q.c i a) + (𝔼 b, load Q.c j b) - dens Q.c i j := by
    rw [hg]
    simp only [rest_eq Q.diag hij, expect_add_distrib, expect_sub_distrib,
      expect_const univ_nonempty]
    change _ - dens Q.c i j + (_ - dens Q.c j i) + _ = _
    rw [← dens_symm Q.symm i j]
    ring
  have hd0 : 0 ≤ dens Q.c i j := expect_nonneg fun a _ => Q.part_nonneg i j a
  have hg0 : 0 ≤ g := add_nonneg
    (expect_nonneg fun a _ => expect_nonneg fun b _ => Q.rest_nonneg i j a b) hd0
  have hg1 : g ≤ 1 := by
    have h : ∀ i, 𝔼 a, load Q.c i a ≤ 1 / 2 := fun i =>
      expect_le univ_nonempty fun a _ => Q.load_le i a
    rw [eg]
    linarith [h i, h j]
  -- the mean of `(1 - u * c) * (1 - u * m ± …)`
  have avg : ∀ t : ℝ, 𝔼 a, 𝔼 b, (1 - u * Q.c i j a b - u * rest Q.c i j a b +
      t * (rest Q.c i j a b + Q.c i j a b)) = 1 - u * g + t * g := by
    intro t
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty, hg]
    change 1 - u * dens Q.c i j - _ + t * (_ + dens Q.c i j) = _
    ring
  have hk : mean Q.c u univ / M =
      𝔼 a, 𝔼 b, (1 - u * Q.c i j a b) * (pairWeight Q.c u i j a b / M) := by
    rw [Q.mean_univ hij, expect_div]
    refine expect_congr rfl fun a _ => ?_
    rw [expect_div]
    exact expect_congr rfl fun b _ => by ring
  have bounds : ∀ a b, 1 - u * rest Q.c i j a b - u ^ 2 * rest Q.c i j a b ≤
        pairWeight Q.c u i j a b / M ∧
      pairWeight Q.c u i j a b / M ≤
        1 - u * rest Q.c i j a b + 1.53 * u ^ 2 * rest Q.c i j a b := fun a b => by
    rw [le_div_iff₀ hM, div_le_iff₀ hM]
    exact Q.pairWeight_bounds h0 h1 i j a b
  have hk1 : 1 - u * g - u ^ 2 * g ≤ mean Q.c u univ / M := by
    have := avg (-u ^ 2)
    rw [hk, show 1 - u * g - u ^ 2 * g = 1 - u * g + -u ^ 2 * g by ring, ← this]
    refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bounds a b).1 (Q.factor_nonneg hu1 i j a b))
    have c0 := Q.nonneg i j a b
    have m0 := Q.rest_nonneg i j a b
    have := mul_nonneg c0 m0
    nlinarith [mul_nonneg (sq_nonneg u) c0, mul_nonneg (sq_nonneg u) this,
      mul_nonneg (mul_nonneg h0 (sq_nonneg u)) this]
  have hk2 : mean Q.c u univ / M ≤ 1 - u * g + 1.53 * u ^ 2 * g := by
    rw [hk, ← avg]
    refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
    refine (mul_le_mul_of_nonneg_left (bounds a b).2 (Q.factor_nonneg hu1 i j a b)).trans ?_
    have c0 := Q.nonneg i j a b
    have m0 := Q.rest_nonneg i j a b
    have m1 := Q.rest_le_one i j a b
    have h2 := mul_nonneg c0 m0
    have h3 := mul_nonneg c0 (sub_nonneg.mpr m1)
    nlinarith [mul_nonneg (sq_nonneg u) c0, mul_nonneg (sq_nonneg u) h3,
      mul_nonneg (mul_nonneg h0 (sq_nonneg u)) h2]
  have key := density_estimate h0 h1 (Q.rest_nonneg i j a b) (Q.rest_le_one i j a b) hg0 hg1
    (bounds a b).1 (bounds a b).2 hk1 hk2
  have hkpos : 0 < mean Q.c u univ / M := div_pos hU hM
  have e : pairWeight Q.c u i j a b / mean Q.c u univ - density Q.c u i j a b =
      (pairWeight Q.c u i j a b / M - mean Q.c u univ / M * (1 + u * (g - rest Q.c i j a b))) /
        (mean Q.c u univ / M) := by
    rw [density, ← rest_eq Q.diag hij, eg]
    field_simp
  rw [e, abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
  exact key

end Sys

/-! ### Along the segment between two systems -/

/-- An ordered sum of a symmetric function is twice the sum over the pairs. -/
theorem sum_sum_eq (s : R → R → ℝ) (hs : ∀ i j, s i j = s j i) (hd : ∀ i, s i i = 0) :
    ∑ i, ∑ j, s i j = 2 * ∑ p ∈ (univ ×ˢ univ : Finset (R × R)).filter (fun p => p.1 < p.2),
      s p.1 p.2 := by
  have h : ∀ i j, s i j = (if i < j then s i j else 0) + if j < i then s j i else 0 := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hd]
    · simp [h, h.not_gt, hs i j]
  have h2 : ∑ i, ∑ j, (if j < i then s j i else 0) = ∑ i, ∑ j, if i < j then s i j else 0 :=
    sum_comm
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j]
  simp only [sum_add_distrib]
  rw [h2, sum_filter, sum_product, two_mul]

/-- The system at the point `v` of the segment from `Q` to `P`. -/
def Sys.mix (Q P : Sys R V) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : Sys R V where
  c := along Q.c (P.c - Q.c) v
  symm i j a b := by simp [along, Q.symm i j, P.symm i j]
  diag i a b := by simp [along, Q.diag, P.diag]
  nonneg i j a b := by
    have := Q.nonneg i j a b
    have := P.nonneg i j a b
    simp only [along, Pi.sub_apply]
    nlinarith
  le_one i j a b := by
    have := Q.le_one i j a b
    have := P.le_one i j a b
    simp only [along, Pi.sub_apply]
    nlinarith
  load_le i a := by
    have e : ∑ j, 𝔼 b, along Q.c (P.c - Q.c) v i j a b =
        (1 - v) * (∑ j, 𝔼 b, Q.c i j a b) + v * ∑ j, 𝔼 b, P.c i j a b := by
      simp only [mul_sum, mul_expect, ← sum_add_distrib, ← expect_add_distrib]
      exact sum_congr rfl fun j _ => expect_congr rfl fun b _ => by
        simp only [along, Pi.sub_apply]; ring
    rw [e]
    have := Q.load_le i a
    have := P.load_le i a
    nlinarith

/-- The mean difference of the conflicts of two systems. -/
noncomputable def distance (c c' : R → R → V → V → ℝ) : ℝ :=
  (∑ i, ∑ j, 𝔼 a, 𝔼 b, |c' i j a b - c i j a b|) / 2

theorem abs_rest_sub_le (Q P : Sys R V) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    |(Real.log (mean Q.c u univ) - second Q.c u) - (Real.log (mean P.c u univ) - second P.c u)| ≤
      2.6 * u ^ 3 * distance Q.c P.c := by
  set e := P.c - Q.c with he
  have es : ∀ i j a b, e i j a b = e j i b a := fun i j a b => by
    simp [he, Q.symm i j, P.symm i j]
  have ed : ∀ i a b, e i i a b = 0 := fun i a b => by simp [he, Q.diag, P.diag]
  let pairs : Finset (R × R) := (univ ×ˢ univ).filter fun p => p.1 < p.2
  let φ : ℝ → ℝ := fun v => Real.log (mean (along Q.c e v) u univ) - second (along Q.c e v) u
  let φ' : ℝ → ℝ := fun v => -u * ∑ p ∈ pairs, 𝔼 a, 𝔼 b, e p.1 p.2 a b *
    (pairWeight (along Q.c e v) u p.1 p.2 a b / mean (along Q.c e v) u univ -
      density (along Q.c e v) u p.1 p.2 a b)
  have deriv : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' v) v := by
    rintro v ⟨hv0, hv1⟩
    let M : Sys R V := Q.mix P hv0 hv1
    have hM : along Q.c e v = M.c := rfl
    have hpos := M.mean_pos h0 (by linarith : u ≤ 2 / 5) univ
    have dw : ∀ x : R → V, HasDerivAt (fun v => weight (along Q.c e v) u univ x)
        (∑ p ∈ pairs, (∏ q ∈ pairs.erase p, (1 - u * M.c q.1 q.2 (x q.1) (x q.2))) *
          (-(u * e p.1 p.2 (x p.1) (x p.2)))) v := fun x => by
      have := HasDerivAt.fun_finsetProd (u := pairs) (x := v)
        (f := fun p v => 1 - u * along Q.c e v p.1 p.2 (x p.1) (x p.2))
        (f' := fun p => -(u * e p.1 p.2 (x p.1) (x p.2)))
        fun p _ => ((hasDerivAt_along Q.c e v p.1 p.2 _ _).const_mul u).const_sub 1
      simp only [smul_eq_mul] at this
      exact this
    have dm := hasDerivAt_expect dw
    have em : 𝔼 x : R → V, ∑ p ∈ pairs,
        (∏ q ∈ pairs.erase p, (1 - u * M.c q.1 q.2 (x q.1) (x q.2))) *
          (-(u * e p.1 p.2 (x p.1) (x p.2))) =
        -u * ∑ p ∈ pairs, 𝔼 a, 𝔼 b, e p.1 p.2 a b * pairWeight M.c u p.1 p.2 a b := by
      rw [expect_sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
      rw [← M.expect_pair hne, mul_expect]
      refine expect_congr rfl fun x _ => ?_
      have hf : 1 - u * M.c p.1 p.2 (x p.1) (x p.2) ≠ 0 := by
        have := M.nonneg p.1 p.2 (x p.1) (x p.2)
        have := M.le_one p.1 p.2 (x p.1) (x p.2)
        nlinarith
      have h := M.weight_univ (u := u) hne x
      rw [weight, ← mul_prod_erase _ _ hp] at h
      rw [mul_left_cancel₀ hf h]
      ring
    have dl := (dm.log hpos.ne').sub (hasDerivAt_second Q.c v es u)
    refine dl.congr_deriv ?_
    rw [em, sum_sum_eq (fun i j => 𝔼 a, 𝔼 b, e i j a b * density (along Q.c e v) u i j a b)
      (fun i j => ?_) fun i => by simp [ed]]
    · change _ / mean M.c u univ - _ = -u * ∑ p ∈ pairs, 𝔼 a, 𝔼 b, e p.1 p.2 a b *
        (pairWeight M.c u p.1 p.2 a b / mean M.c u univ - density M.c u p.1 p.2 a b)
      simp only [mul_sub, expect_sub_distrib, sum_sub_distrib, mul_div_assoc', ← expect_div,
        ← sum_div]
      change _ - -u * (2 * ∑ p ∈ pairs, 𝔼 a, 𝔼 b, e p.1 p.2 a b * density M.c u p.1 p.2 a b) / 2
        = _
      ring
    · rw [expect_comm]
      refine expect_congr rfl fun b _ => expect_congr rfl fun a _ => ?_
      rw [es i j, density, density, hM, dens_symm M.symm i j]
      ring
  have bound : ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖φ' v‖ ≤ 2.6 * u ^ 3 * distance Q.c P.c := by
    rintro v ⟨hv0, hv1⟩
    let M : Sys R V := Q.mix P hv0 hv1
    have hd : distance Q.c P.c = ∑ p ∈ pairs, 𝔼 a, 𝔼 b, |e p.1 p.2 a b| := by
      rw [distance, sum_sum_eq _ (fun i j => ?_) fun i => by simp [Q.diag, P.diag]]
      · rw [mul_div_cancel_left₀ _ two_ne_zero]
        rfl
      · rw [expect_comm]
        simp only [Q.symm i j, P.symm i j]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h0, hd]
    calc _ ≤ u * ∑ p ∈ pairs, 𝔼 a, 𝔼 b, |e p.1 p.2 a b| * (2.6 * u ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) h0
          refine sum_le_sum fun p hp => (abs_expect_le _ _).trans ?_
          refine expect_le_expect fun a _ => (abs_expect_le _ _).trans ?_
          refine expect_le_expect fun b _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (M.abs_pairWeight_sub_le h0 h1 (mem_filter.mp hp).2.ne a b) (abs_nonneg _)
      _ = _ := by
          simp only [← expect_mul, ← sum_mul]
          ring
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (deriv v hv).hasDerivWithinAt) bound (Set.right_mem_Icc.mpr zero_le_one)
    (Set.left_mem_Icc.mpr zero_le_one)
  have e0 : along Q.c e 0 = Q.c := by ext; simp [along]
  have e1 : along Q.c e 1 = P.c := by ext; simp [along, he]
  simpa [φ, e0, e1, Real.norm_eq_abs] using key

end SoftConflicts
