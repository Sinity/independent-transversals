module

public import SoftConflicts.Mean
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# The second order

`second c u` is the expansion of `log (mean c u univ)` to the second order in `u`, as an explicit
polynomial. `second_eq` writes it with the defects of the pairs of rows, and `hasDerivAt_second`
is its derivative along a segment between two systems.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators

variable {R V : Type*} [Fintype R] [Fintype V]

/-- The probability of a conflict between the rows `i` and `j`. -/
noncomputable def dens (c : R → R → V → V → ℝ) (i j : R) : ℝ := 𝔼 a, part c i j a

/-- The load of the label `a` of the row `i`. -/
noncomputable def load (c : R → R → V → V → ℝ) (i : R) (a : V) : ℝ := ∑ j, part c i j a

/-- The variance of a function of one label. -/
noncomputable def var (f : V → ℝ) : ℝ := 𝔼 a, f a ^ 2 - (𝔼 a, f a) ^ 2

/-- The second-order polynomial of `log (mean c u univ)`. -/
noncomputable def second (c : R → R → V → V → ℝ) (u : ℝ) : ℝ :=
  -u * ((∑ i, ∑ j, dens c i j) / 2) + u ^ 2 / 2 *
    (∑ i, var (load c i) - ∑ i, ∑ j, var (part c i j) - (∑ i, ∑ j, dens c i j ^ 2) / 2)

/-- The defect of the pair of rows `i`, `j`. -/
noncomputable def defect (c : R → R → V → V → ℝ) (i j : R) : ℝ :=
  𝔼 a, 𝔼 b, (c i j a b * (2 * (1 / 2 - part c i j a) * (1 / 2 - part c j i b) + 1 / 4 -
    part c i j a * part c j i b) + (1 - c i j a b) * (part c i j a * part c j i b))

theorem var_nonneg [Nonempty V] (f : V → ℝ) : 0 ≤ var f := by
  have h : var f = 𝔼 a, (f a - 𝔼 b, f b) ^ 2 := by
    have : ∀ a, (f a - 𝔼 b, f b) ^ 2 = f a ^ 2 - f a * (2 * 𝔼 b, f b) + (𝔼 b, f b) ^ 2 :=
      fun a => by ring
    simp only [this, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      expect_const univ_nonempty, var]
    ring
  rw [h]
  exact expect_nonneg fun a _ => sq_nonneg _

section
variable {c : R → R → V → V → ℝ} (hs : ∀ i j a b, c i j a b = c j i b a)
include hs

omit [Fintype R] in
theorem expect_part_swap (i j : R) (g : V → ℝ) :
    𝔼 a, 𝔼 b, c i j a b * g b = 𝔼 b, part c j i b * g b := by
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [← expect_mul, part]
  simp only [hs i j]

omit [Fintype R] in
theorem dens_symm (i j : R) : dens c i j = dens c j i := by
  have h := expect_part_swap hs i j fun _ => 1
  simp only [mul_one] at h
  exact h

omit [Fintype R] in
theorem defect_eq [Nonempty V] (i j : R) :
    defect c i j = 3 / 4 * dens c i j - 𝔼 a, part c i j a ^ 2 - 𝔼 b, part c j i b ^ 2 +
      dens c i j ^ 2 := by
  have h1 : ∀ a b, c i j a b * (2 * (1 / 2 - part c i j a) * (1 / 2 - part c j i b) + 1 / 4 -
      part c i j a * part c j i b) + (1 - c i j a b) * (part c i j a * part c j i b) =
      c i j a b * (3 / 4 - part c i j a) - c i j a b * part c j i b +
        part c i j a * part c j i b := fun a b => by ring
  unfold defect
  simp only [h1, expect_add_distrib, expect_sub_distrib]
  rw [expect_part_swap hs]
  simp only [← expect_mul, ← mul_expect]
  have h2 : ∀ a, part c i j a * (3 / 4 - part c i j a) =
      3 / 4 * part c i j a - part c i j a ^ 2 := fun a => by ring
  change (𝔼 a, part c i j a * (3 / 4 - part c i j a)) - 𝔼 b, part c j i b * part c j i b +
    dens c i j * dens c j i = _
  rw [← dens_symm hs i j]
  simp only [h2, expect_sub_distrib, ← mul_expect, ← sq]
  rfl

/-- The second order in terms of the defects. -/
theorem second_eq [Nonempty V] (u : ℝ) :
    second c u = -u * ((∑ i, ∑ j, dens c i j) / 2) * (1 + 3 * u / 8) + u ^ 2 / 2 *
      ((∑ i, ∑ j, defect c i j) / 2 + ∑ i, var (load c i)) := by
  have h1 : ∑ i, ∑ j, 𝔼 b, part c j i b ^ 2 = ∑ i, ∑ j, 𝔼 a, part c i j a ^ 2 := sum_comm
  have h2 : ∑ i, ∑ j, defect c i j = 3 / 4 * (∑ i, ∑ j, dens c i j) -
      2 * (∑ i, ∑ j, 𝔼 a, part c i j a ^ 2) + ∑ i, ∑ j, dens c i j ^ 2 := by
    simp only [defect_eq hs, sum_add_distrib, sum_sub_distrib, h1, ← mul_sum]
    ring
  have h3 : ∑ i, ∑ j, var (part c i j) =
      ∑ i, ∑ j, 𝔼 a, part c i j a ^ 2 - ∑ i, ∑ j, dens c i j ^ 2 := by
    simp only [var, sum_sub_distrib]
    rfl
  rw [second, h2, h3]
  ring

end

/-! ### The derivative along a segment -/

theorem hasDerivAt_expect {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {v : ℝ}
    (h : ∀ i, HasDerivAt (fun v => f v i) (f' i) v) :
    HasDerivAt (fun v => 𝔼 i, f v i) (𝔼 i, f' i) v := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum fun i _ => h i).div_const _

/-- The point `v` of the segment from `c` in the direction `e`. -/
def along (c e : R → R → V → V → ℝ) (v : ℝ) (i j : R) (a b : V) : ℝ := c i j a b + v * e i j a b

section
variable (c e : R → R → V → V → ℝ) (v : ℝ)

omit [Fintype R] [Fintype V] in
theorem hasDerivAt_along (i j : R) (a b : V) :
    HasDerivAt (fun v => along c e v i j a b) (e i j a b) v := by
  simpa [along] using ((hasDerivAt_id v).mul_const (e i j a b)).const_add (c i j a b)

omit [Fintype R] in
theorem hasDerivAt_part (i j : R) (a : V) :
    HasDerivAt (fun v => part (along c e v) i j a) (part e i j a) v :=
  hasDerivAt_expect fun b => hasDerivAt_along c e v i j a b

omit [Fintype R] in
theorem hasDerivAt_dens (i j : R) :
    HasDerivAt (fun v => dens (along c e v) i j) (dens e i j) v :=
  hasDerivAt_expect fun a => hasDerivAt_part c e v i j a

theorem hasDerivAt_load (i : R) (a : V) :
    HasDerivAt (fun v => load (along c e v) i a) (load e i a) v :=
  HasDerivAt.fun_sum fun j _ => hasDerivAt_part c e v i j a

theorem hasDerivAt_var {f : ℝ → V → ℝ} {f' : V → ℝ} {v : ℝ}
    (h : ∀ a, HasDerivAt (fun v => f v a) (f' a) v) :
    HasDerivAt (fun v => var (f v))
      (2 * (𝔼 a, f v a * f' a) - 2 * ((𝔼 a, f v a) * 𝔼 a, f' a)) v := by
  have h1 := (hasDerivAt_expect fun a => (h a).fun_pow 2).sub ((hasDerivAt_expect h).fun_pow 2)
  refine h1.congr_deriv ?_
  have h2 : ∀ i, ((2 : ℕ) : ℝ) * f v i ^ (2 - 1) * f' i = 2 * (f v i * f' i) := fun i => by
    norm_num [mul_assoc]
  simp only [h2, ← mul_expect]
  norm_num [mul_assoc]

/-- The first two orders of the weight of a pair of labels. -/
noncomputable def density (c : R → R → V → V → ℝ) (u : ℝ) (i j : R) (a b : V) : ℝ :=
  1 + u * ((𝔼 a, load c i a) + (𝔼 b, load c j b) - dens c i j -
    (load c i a - part c i j a + (load c j b - part c j i b)))

variable {e}

/-- The derivative of the second-order polynomial. -/
theorem hasDerivAt_second (he : ∀ i j a b, e i j a b = e j i b a)
    (u : ℝ) : HasDerivAt (fun v => second (along c e v) u)
      (-u * ((∑ i, ∑ j, 𝔼 a, 𝔼 b, e i j a b * density (along c e v) u i j a b) / 2)) v := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    hasDerivAt_dens c e v i j
  have h2 := HasDerivAt.fun_sum (u := univ) fun i _ => hasDerivAt_var (hasDerivAt_load c e v i)
  have h3 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    hasDerivAt_var (hasDerivAt_part c e v i j)
  have h4 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hasDerivAt_dens c e v i j).fun_pow 2
  refine (((h1.div_const 2).const_mul (-u)).add
    (((h2.sub h3).sub (h4.div_const 2)).const_mul (u ^ 2 / 2))).congr_deriv ?_
  generalize along c e v = c
  let T := fun i j => 𝔼 a, part e i j a * (load c i a - part c i j a)
  have inner : ∀ i j, 𝔼 a, 𝔼 b, e i j a b * density c u i j a b =
      dens e i j * (1 + u * ((𝔼 a, load c i a) + (𝔼 b, load c j b) - dens c i j)) -
        u * (T i j + T j i) := by
    intro i j
    have h : ∀ a b, e i j a b * density c u i j a b =
        e i j a b * (1 + u * ((𝔼 a, load c i a) + (𝔼 b, load c j b) - dens c i j)) -
          u * (e i j a b * (load c i a - part c i j a)) -
          u * (e i j a b * (load c j b - part c j i b)) := fun a b => by
      unfold density; ring
    simp only [h, expect_sub_distrib, ← mul_expect]
    rw [expect_part_swap he i j fun b => load c j b - part c j i b]
    simp only [← expect_mul]
    change dens e i j * _ - u * T i j - u * T j i = _
    ring
  have sT : ∑ i, ∑ j, T j i = ∑ i, ∑ j, T i j := sum_comm
  have sL : ∑ i, ∑ j, dens e i j * (𝔼 b, load c j b) =
      ∑ i, ∑ j, dens e i j * 𝔼 a, load c i a := by
    rw [sum_comm]
    simp only [dens_symm he]
  have eT : ∑ i, ∑ j, T i j = ∑ i, (𝔼 a, load c i a * load e i a) -
      ∑ i, ∑ j, 𝔼 a, part c i j a * part e i j a := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← expect_sum_comm, ← expect_sum_comm, ← expect_sub_distrib]
    refine expect_congr rfl fun a _ => ?_
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_comm (load c i a)]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  have eL : ∑ i, (𝔼 a, load c i a) * (𝔼 a, load e i a) =
      ∑ i, ∑ j, dens e i j * 𝔼 a, load c i a := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, mul_comm]
    congr 1
    exact expect_sum_comm _ _ _
  have expand : ∑ i, ∑ j, 𝔼 a, 𝔼 b, e i j a b * density c u i j a b =
      ∑ i, ∑ j, dens e i j + u * (2 * ∑ i, ∑ j, dens e i j * 𝔼 a, load c i a) -
        u * (∑ i, ∑ j, dens c i j * dens e i j) - u * (2 * ∑ i, ∑ j, T i j) := by
    have h : ∀ i j, 𝔼 a, 𝔼 b, e i j a b * density c u i j a b =
        dens e i j + u * (dens e i j * 𝔼 a, load c i a) + u * (dens e i j * 𝔼 b, load c j b) -
          u * (dens c i j * dens e i j) - u * T i j - u * T j i := fun i j => by
      rw [inner]; ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sT, sL]
    ring
  rw [expand, eT]
  simp only [sum_sub_distrib, ← mul_sum, eL, mul_assoc, pow_one, Nat.cast_ofNat,
    Nat.add_one_sub_one]
  change _ + u ^ 2 / 2 * (_ - (_ - 2 * ∑ i, ∑ j, dens c i j * dens e i j) - _) = _
  ring

end

end SoftConflicts
