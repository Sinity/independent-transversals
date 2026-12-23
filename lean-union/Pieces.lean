module

public import Gurvits.Permanent
public import EqualRows.Capacity
import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

/-!
# Van der Waerden's bound for rows of labels in pieces

There are `n` rows of labels. The labels in each row have probabilities of sum `1`, and all labels
are divided into pieces of total weight at most `1`. Independent random labels, one from each row,
lie in `n` different pieces with probability at least `n! / n ^ n`. If there are exactly `n` pieces,
this is van der Waerden's bound for the permanent of a doubly stochastic matrix.

Let `a i j` be the weight of piece `j` in row `i`, and let `L j = ∑ i, a i j * x i`. The elementary
symmetric polynomial `e_n (L)` of the linear forms `L j` is real-stable, because it is a coefficient
of the polynomial `∏ j, (t + L j)`. It is homogeneous of degree `n` in `x_1, …, x_n`, and the
coefficient of `x_1 ⋯ x_n` is the probability in question. By Gurvits' inequality it remains to show
`e_n (L) ≥ x_1 ⋯ x_n`. With the weights `c j ≤ 1` of the pieces, `e_n (L) ≥ ∏ j, (L j / c j) ^ c j`
by the capacity bound for elementary symmetric polynomials (`EqualRows.prod_div_rpow_le_indepSum`
for the graph without edges), and the inequality of the means gives the rest.
-/

namespace Pieces
open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (IsRealStable)

/-- All coefficients with respect to the first variable are real-stable. -/
theorem isRealStable_coeff_finSuccEquiv {n : ℕ} (k : ℕ) : ∀ {p : MvPolynomial (Fin (n + 1)) ℝ},
    IsRealStable p → (∀ m, 0 ≤ p.coeff m) → IsRealStable ((finSuccEquiv ℝ n p).coeff k) := by
  induction k with
  | zero => exact fun hs hnn => isRealStable_coeff_zero hs hnn
  | succ k ih =>
    intro p hs hnn
    have h := ih (isRealStable_pderiv_zero hs hnn) fun m => by
      rw [coeff_pderiv]
      exact mul_nonneg (hnn _) (by positivity)
    have heq : (finSuccEquiv ℝ n (pderiv 0 p)).coeff k =
        C ((k : ℝ) + 1) * (finSuccEquiv ℝ n p).coeff (k + 1) := by
      ext m
      rw [finSuccEquiv_coeff_coeff, coeff_pderiv, coeff_C_mul, finSuccEquiv_coeff_coeff,
        show m.cons (k + 1) = m.cons k + Finsupp.single 0 1 from Finsupp.ext <|
          Fin.cases (by simp) fun j => by simp, Finsupp.cons_zero, mul_comm]
    rw [heq] at h
    rcases h with h | h
    · have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      exact Or.inl ((mul_eq_zero.mp h).resolve_left fun h0 => hk (C_eq_zero.mp h0))
    · exact Or.inr fun z hz h0 => h z hz (by rw [map_mul, h0, mul_zero])

section Forms
variable {n : ℕ} {κ : Type*} [Fintype κ] (a : Fin n → κ → ℝ)

/-- The linear form `∑ i, a i j * x i` of the piece `j`. -/
noncomputable def form (j : κ) : MvPolynomial (Fin n) ℝ := ∑ i, C (a i j) * X i

/-- The elementary symmetric polynomial of degree `n` of the linear forms. -/
noncomputable def esymmForms : MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ powersetCard n (univ : Finset κ), ∏ j ∈ S, form a j

/-- The product of all `t + form a j`, where `t` is the variable `X 0`. -/
noncomputable def shiftedProd : MvPolynomial (Fin (n + 1)) ℝ :=
  ∏ j, (X 0 + ∑ i, C (a i j) * X (Fin.succ i))

theorem coeff_shiftedProd (hn : n ≤ Fintype.card κ) :
    (finSuccEquiv ℝ n (shiftedProd a)).coeff (Fintype.card κ - n) = esymmForms a := by
  have hC : ∀ r : ℝ, finSuccEquiv ℝ n (C r) = Polynomial.C (C r) := fun r => by
    simp [finSuccEquiv_apply]
  have h : finSuccEquiv ℝ n (shiftedProd a) = ∏ j, (Polynomial.X + Polynomial.C (form a j)) := by
    simp only [shiftedProd, form, map_prod, map_add, map_sum, map_mul, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, hC]
  rw [h, Finset.prod_X_add_C_coeff univ (form a) (by simp), card_univ, Nat.sub_sub_self hn,
    esymmForms]

variable {a}

theorem shiftedProd_coeff_nonneg (ha : ∀ i j, 0 ≤ a i j) : ∀ m, 0 ≤ (shiftedProd a).coeff m := by
  classical
  refine prod_induction _ (fun p : MvPolynomial (Fin (n + 1)) ℝ => ∀ m, 0 ≤ p.coeff m)
    (fun p q hp hq m => ?_) (fun m => ?_) fun j _ m => ?_
  · rw [coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)
  · rw [coeff_one]
    split_ifs <;> norm_num
  · have hX : ∀ i, 0 ≤ (X i : MvPolynomial (Fin (n + 1)) ℝ).coeff m := fun i => by
      rw [coeff_X]
      split_ifs <;> norm_num
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_sum]
    exact add_nonneg (hX 0) (sum_nonneg fun i _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (ha i j) (hX _))

theorem isRealStable_shiftedProd (ha : ∀ i j, 0 ≤ a i j) : IsRealStable (shiftedProd a) := by
  refine Or.inr fun z hz => ?_
  rw [shiftedProd, map_prod]
  refine prod_ne_zero_iff.mpr fun j _ h => ?_
  have him : 0 < (aeval z (X 0 + ∑ i, C (a i j) * X (Fin.succ i) :
      MvPolynomial (Fin (n + 1)) ℝ)).im := by
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, Complex.add_im,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg (hz 0) (sum_nonneg fun i _ => mul_nonneg (ha i j) (hz _).le)
  rw [h, Complex.zero_im] at him
  exact lt_irrefl 0 him

theorem isHomogeneous_esymmForms : (esymmForms a).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ n fun S hS => ?_
  have h := IsHomogeneous.prod S (form a) (fun _ => 1) fun j _ =>
    IsHomogeneous.sum univ _ 1 fun i _ => by
      simpa using (isHomogeneous_C _ (a i j)).mul (isHomogeneous_X ℝ i)
  simpa [(mem_powersetCard.mp hS).2] using h

open scoped Classical in
/-- The coefficient of `x_1 ⋯ x_n` is the sum over the choices of different pieces. -/
theorem coeff_esymmForms : (esymmForms a).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) =
    ∑ f : Fin n → κ with Function.Injective f, ∏ i, a i (f i) := by
  have maps : ∀ f ∈ ({f | Function.Injective f} : Finset (Fin n → κ)),
      univ.image f ∈ powersetCard n (univ : Finset κ) := fun f hf =>
    mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hf).2, card_univ, Fintype.card_fin]⟩
  rw [esymmForms, coeff_sum, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = n := (mem_powersetCard.mp hS).2
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have h1 : ∏ j ∈ S, form a j =
      Matrix.rowLinearProd (Matrix.of fun k i => a i (e k)) := by
    rw [← prod_coe_sort, ← e.prod_comp]
    rfl
  rw [h1, Matrix.rowLinearProd_coeff_ones, Matrix.permanent]
  refine sum_bij (fun σ _ i => (e (σ i) : κ)) (fun σ _ => ?_) (fun σ _ τ _ h => ?_)
    (fun f hf => ?_) fun _ _ => rfl
  · have hinj : Function.Injective fun i => (e (σ i) : κ) :=
      Subtype.val_injective.comp (e.injective.comp σ.injective)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinj⟩, eq_of_subset_of_card_le ?_ ?_⟩
    · exact image_subset_iff.mpr fun i _ => (e (σ i)).2
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard]
  · exact Equiv.ext fun i => e.injective (Subtype.ext (congrFun h i))
  · obtain ⟨hf, himage⟩ := mem_filter.mp hf
    have hmem : ∀ i, f i ∈ S := fun i => himage ▸ mem_image_of_mem f (mem_univ i)
    have hinj : Function.Injective fun i => e.symm ⟨f i, hmem i⟩ := fun i j h =>
      (mem_filter.mp hf).2 (congrArg Subtype.val (e.symm.injective h))
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), mem_univ _,
      funext fun i => by simp⟩

end Forms

open scoped Classical in
private theorem bound_fin {n : ℕ} {κ : Type*} [Fintype κ] {a p : Fin n → κ → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1)
    (col : ∀ j, ∑ i, p i j ≤ 1) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * ∏ i, ∏ j, (a i j / p i j) ^ p i j ≤
      ∑ f : Fin n → κ with Function.Injective f, ∏ i, a i (f i) := by
  have hc0 : ∀ j, 0 ≤ ∑ i, p i j := fun j => sum_nonneg fun i _ => hp i j
  have total : ∑ j, ∑ i, p i j = n := by
    rw [sum_comm]
    simp [row]
  have hn : n ≤ Fintype.card κ := by
    have h := sum_le_sum fun j (_ : j ∈ univ) => col j
    rw [total] at h
    simpa using h
  have hs := isRealStable_coeff_finSuccEquiv (Fintype.card κ - n) (isRealStable_shiftedProd ha)
    (shiftedProd_coeff_nonneg ha)
  have hnn : ∀ m, 0 ≤ (esymmForms a).coeff m := fun m => by
    rw [← coeff_shiftedProd a hn, finSuccEquiv_coeff_coeff]
    exact shiftedProd_coeff_nonneg ha _
  rw [coeff_shiftedProd a hn] at hs
  rw [← coeff_esymmForms]
  refine (mul_le_mul_of_nonneg_left (le_capacity_of_forall fun x hx => ?_) (by positivity)).trans
    (factorial_div_pow_mul_capacity_le_coeff hs hnn isHomogeneous_esymmForms)
  have heval : eval x (esymmForms a) =
      EqualRows.indepSum (⊥ : SimpleGraph κ) n fun j => ∑ i, a i j * x i := by
    simp only [esymmForms, form, EqualRows.indepSum, map_sum, map_prod, map_mul, eval_C, eval_X]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [mem_powersetCard, SimpleGraph.isNIndepSet_iff, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  have light : EqualRows.LightNeighbourhoods (⊥ : SimpleGraph κ) fun j => ∑ i, p i j := fun j => by
    simpa using col j
  rw [heval]
  refine le_trans ?_ (EqualRows.prod_div_rpow_le_indepSum hc0 total light fun j =>
    sum_nonneg fun i _ => mul_nonneg (ha i j) (hx i).le)
  have hx' : ∏ i, x i = ∏ i, ∏ j, x i ^ p i j := prod_congr rfl fun i _ => by
    rw [← Real.rpow_sum_of_pos (hx i), row i, Real.rpow_one]
  have hcomb : (∏ i, ∏ j, (a i j / p i j) ^ p i j) * ∏ i, x i =
      ∏ j, ∏ i, (a i j * x i / p i j) ^ p i j := by
    rw [hx', ← prod_mul_distrib, prod_comm]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← Real.mul_rpow (div_nonneg (ha i j) (hp i j)) (hx i).le, div_mul_eq_mul_div]
  rw [hcomb]
  have hy : ∀ i j, 0 ≤ a i j * x i := fun i j => mul_nonneg (ha i j) (hx i).le
  refine prod_le_prod₀ (fun j _ => prod_nonneg fun i _ =>
    Real.rpow_nonneg (div_nonneg (hy i j) (hp i j)) _) fun j _ => ?_
  rcases (hc0 j).eq_or_lt with h | h
  · have h0 : ∀ i, p i j = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hp i j).mp h.symm i (mem_univ i)
    simp [h0]
  · have key := Gurvits.prod_div_rpow_le_sum (q := fun i => p i j / ∑ i, p i j)
      (y := fun i => a i j * x i / ∑ i, p i j) (fun i => div_nonneg (hp i j) h.le)
      (by rw [← sum_div, div_self h.ne']) fun i => div_nonneg (hy i j) h.le
    rw [← sum_div] at key
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (prod_nonneg fun i _ => Real.rpow_nonneg
      (div_nonneg (div_nonneg (hy i j) h.le) (div_nonneg (hp i j) h.le)) _) key h.le)
    rw [← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg
      (div_nonneg (div_nonneg (hy i j) h.le) (div_nonneg (hp i j) h.le)) _]
    refine prod_congr rfl fun i _ => ?_
    rw [div_div_div_cancel_right₀ h.ne', ← Real.rpow_mul (div_nonneg (hy i j) (hp i j)),
      div_mul_cancel₀ _ h.ne']

section Main
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Classical in
/-- **Rectangular capacity bound.** Let `p` be a nonnegative matrix with row sums `1` and column
sums at most `1`, and let `a ≥ 0`. The sum of `∏ i, a i (f i)` over all injective `f` is at least
`n! / n ^ n` times the product of all `(a i j / p i j) ^ p i j`. -/
theorem factorial_div_pow_mul_prod_le_sum_injective {a p : ι → κ → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (col : ∀ j, ∑ i, p i j ≤ 1) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
      ∏ i, ∏ j, (a i j / p i j) ^ p i j ≤
        ∑ f : ι → κ with Function.Injective f, ∏ i, a i (f i) := by
  let e := Fintype.equivFin ι
  have h := bound_fin (a := fun k => a (e.symm k)) (p := fun k => p (e.symm k)) (fun _ => ha _)
    (fun _ => hp _) (fun _ => row _) fun j => (e.symm.sum_comp fun i => p i j).trans_le (col j)
  rw [e.symm.prod_comp fun i => ∏ j, (a i j / p i j) ^ p i j] at h
  refine h.trans (le_of_eq (sum_nbij' (fun f => f ∘ e) (fun g => g ∘ e.symm) (fun f hf => ?_)
    (fun g hg => ?_) (fun f _ => ?_) (fun g _ => ?_) fun f _ => ?_))
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.comp e.injective⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.comp e.symm.injective⟩
  · funext k
    simp
  · funext i
    simp
  · rw [← e.symm.prod_comp]
    simp

open scoped Classical in
/-- Independent random columns `f i`, chosen with the probabilities `p i j`, are all different with
probability at least `n! / n ^ n`, if all column sums of `p` are at most `1`. -/
theorem factorial_div_pow_le_sum_injective {p : ι → κ → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (row : ∀ i, ∑ j, p i j = 1) (col : ∀ j, ∑ i, p i j ≤ 1) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤
      ∑ f : ι → κ with Function.Injective f, ∏ i, p i (f i) := by
  refine le_trans (le_of_eq ?_) (factorial_div_pow_mul_prod_le_sum_injective hp hp row col)
  rw [prod_eq_one fun i _ => prod_eq_one fun j _ => ?_, mul_one]
  by_cases h : p i j = 0
  · rw [h, Real.rpow_zero]
  · rw [div_self h, Real.one_rpow]

variable {Λ : ι → Type*} [∀ i, Fintype (Λ i)]

open scoped Classical in
/-- **Labels in pieces.** The labels `x` in each row `i` have weights `m i x` of sum `1`, every
piece has weight at most `1`, and labels in conflict belong to the same piece. Then the choices of
one label from each row without conflict have weight at least `n! / n ^ n`. -/
theorem factorial_div_pow_le_sum_no_conflict {m : ∀ i, Λ i → ℝ} (hm : ∀ i x, 0 ≤ m i x)
    (row : ∀ i, ∑ x, m i x = 1) (piece : ∀ i, Λ i → κ)
    (light : ∀ j, ∑ i, ∑ x with piece i x = j, m i x ≤ 1) {C : ∀ i j, Λ i → Λ j → Prop}
    (hC : ∀ i j x y, i ≠ j → C i j x y → piece i x = piece j y) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤
      ∑ f : ∀ i, Λ i with ∀ i j, i ≠ j → ¬ C i j (f i) (f j), ∏ i, m i (f i) := by
  have h := factorial_div_pow_le_sum_injective (p := fun i j => ∑ x with piece i x = j, m i x)
    (fun i j => sum_nonneg fun x _ => hm i x)
    (fun i => (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans (row i)) light
  have hfiber : ∑ g : ι → κ with Function.Injective g, ∏ i, ∑ x with piece i x = g i, m i x =
      ∑ f : ∀ i, Λ i with Function.Injective fun i => piece i (f i), ∏ i, m i (f i) := by
    rw [← sum_fiberwise_of_maps_to (g := fun (f : ∀ i, Λ i) i => piece i (f i))
      (t := {g | Function.Injective g}) fun f hf => by simpa using hf]
    refine sum_congr rfl fun g hg => ?_
    rw [prod_univ_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    exact ⟨fun hf => ⟨(funext hf : (fun i => piece i (f i)) = g) ▸ (mem_filter.mp hg).2, funext hf⟩,
      fun hf => congrFun hf.2⟩
  rw [hfiber] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ =>
    prod_nonneg fun i _ => hm i _)
  exact mem_filter.mpr ⟨mem_univ _, fun i j hij hCij =>
    hij ((mem_filter.mp hf).2 (hC i j _ _ hij hCij))⟩

open scoped Classical in
/-- **Counting form.** If every row has `r` labels, every piece has at most `r` labels, and labels
in conflict belong to the same piece, there are at least `r ^ n * n! / n ^ n` choices without
conflict. -/
theorem pow_mul_factorial_div_pow_le_card {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i, Fintype.card (Λ i) = r) (piece : ∀ i, Λ i → κ)
    (light : ∀ j, ∑ i, #{x | piece i x = j} ≤ r)
    {C : ∀ i j, Λ i → Λ j → Prop} (hC : ∀ i j x y, i ≠ j → C i j x y → piece i x = piece j y) :
    (r : ℝ) ^ Fintype.card ι *
      ((Fintype.card ι).factorial / (Fintype.card ι : ℝ) ^ Fintype.card ι) ≤
        #{f : ∀ i, Λ i | ∀ i j, i ≠ j → ¬ C i j (f i) (f j)} := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h := factorial_div_pow_le_sum_no_conflict (m := fun i (_ : Λ i) => (r : ℝ)⁻¹)
    (fun _ _ => by positivity) (fun i => by simp [hcard, hr'.ne']) piece (fun j => ?_) hC
  · simp only [prod_const, sum_const, nsmul_eq_mul, card_univ, inv_pow] at h
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (h.trans_eq (div_eq_mul_inv _ _).symm)
  · simp only [sum_const, nsmul_eq_mul, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_one hr']
    exact_mod_cast light j

end Main
end Pieces
