module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Two rows

Two rows of labels carry positive weights `a` and `b` of sum `1`, and `R x y` says that the labels
`x` and `y` are in conflict. If the labels in conflict with `x` or with `y` have total weight at
most `1` whenever `x` and `y` are in conflict, then there is a random pair without conflict that
contains every label with its prescribed probability and whose density `ρ` with respect to
independent choices satisfies `E ρ ^ 2 ≤ 2`. In particular its relative entropy is at most `log 2`.

For `0 < ε < 1` a linear system with a positive definite matrix gives a density `ρ` in which every
conflict has the factor `ε`. The matrix has no positive entries off the diagonal, so the solution is
nonnegative. A compactness argument removes `ε`.
-/

@[expose] public section

namespace EqualRows
open Finset

section LinearSystem

variable {V : Type*} [Fintype V] {q m : V → ℝ} {A : V → V → ℝ} {ε : ℝ}

/-- If `s + t ≤ 1`, then `2 h k` is at most `(1 - s) / s * h ^ 2 + (1 - t) / t * k ^ 2`. -/
theorem two_mul_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ 1) (h k : ℝ) :
    2 * (h * k) ≤ (1 - s) / s * h ^ 2 + (1 - t) / t * k ^ 2 := by
  have h1 : t / s * h ^ 2 ≤ (1 - s) / s * h ^ 2 := by gcongr; linarith
  have h2 : s / t * k ^ 2 ≤ (1 - t) / t * k ^ 2 := by gcongr; linarith
  have h3 : t / s * h ^ 2 + s / t * k ^ 2 - 2 * (h * k) = (t * h - s * k) ^ 2 / (s * t) := by
    field_simp
    ring
  have h4 : 0 ≤ (t * h - s * k) ^ 2 / (s * t) := by positivity
  linarith

/-- The quadratic form of the conflicts. Here `A x y` is `1` if `x` and `y` are in conflict and `0`
otherwise, and `m x` is the weight of the labels in conflict with `x`. -/
theorem quadratic_form_le (hq : ∀ x, 0 < q x) (hA : ∀ x y, A x y = 0 ∨ A x y = 1)
    (symm : ∀ x y, A x y = A y x) (hm : ∀ x, m x = ∑ y, A x y * q y)
    (union : ∀ x y, A x y = 1 → m x + m y ≤ 1) (h : V → ℝ) :
    ∑ x, ∑ y, q x * h x * (A x y * q y * h y) ≤ ∑ x, q x * ((1 - m x) * h x ^ 2) := by
  have A0 : ∀ x y, 0 ≤ A x y := fun x y => by obtain h | h := hA x y <;> simp [h]
  have m_pos : ∀ x y, A x y = 1 → 0 < m x := fun x y hxy => by
    rw [hm]
    exact sum_pos' (fun z _ => mul_nonneg (A0 x z) (hq z).le) ⟨y, mem_univ y, by simp [hxy, hq y]⟩
  let f : V → ℝ := fun x => (1 - m x) / m x * h x ^ 2
  have pair : ∀ x y, 2 * (q x * h x * (A x y * q y * h y)) ≤
      q x * f x * (A x y * q y) + q y * f y * (A y x * q x) := by
    intro x y
    obtain h0 | h1 := hA x y
    · simp [h0, symm y x]
    · have := two_mul_le (m_pos x y h1) (m_pos y x (symm x y ▸ h1)) (union x y h1) (h x) (h y)
      have := mul_le_mul_of_nonneg_left this (mul_pos (hq x) (hq y)).le
      rw [symm y x, h1]
      simp only [f]
      linarith
  have total : ∑ x, ∑ y, q x * f x * (A x y * q y) = ∑ x, q x * (f x * m x) :=
    sum_congr rfl fun x _ => by rw [← mul_sum, ← hm, mul_assoc]
  have weight : ∀ x, f x * m x ≤ (1 - m x) * h x ^ 2 := by
    intro x
    obtain h0 | h0 := (show 0 ≤ m x from hm x ▸
      sum_nonneg fun y _ => mul_nonneg (A0 x y) (hq y).le).eq_or_lt
    · rw [← h0]
      nlinarith [sq_nonneg (h x)]
    · refine le_of_eq ?_
      simp only [f]
      field_simp
  have double := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => pair x y
  have twice : ∑ x, ∑ y, 2 * (q x * h x * (A x y * q y * h y)) =
      2 * ∑ x, ∑ y, q x * h x * (A x y * q y * h y) := by
    simp only [mul_sum]
  simp only [sum_add_distrib] at double
  rw [twice, sum_comm (f := fun x y => q y * f y * (A y x * q x)), total] at double
  have := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (weight x) (hq x).le
  linarith

/-- The linear system `z - (1 - ε) (m z + T z) = 1`, where `T z` sums `z` over the conflicts, has a
nonnegative solution. -/
theorem exists_nonneg_solution (hq : ∀ x, 0 < q x) (hA : ∀ x y, A x y = 0 ∨ A x y = 1)
    (symm : ∀ x y, A x y = A y x) (hm : ∀ x, m x = ∑ y, A x y * q y)
    (union : ∀ x y, A x y = 1 → m x + m y ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ z : V → ℝ, (∀ x, 0 ≤ z x) ∧
      ∀ x, z x - (1 - ε) * (m x * z x + ∑ y, A x y * q y * z y) = 1 := by
  let Z : (V → ℝ) →ₗ[ℝ] V → ℝ :=
    { toFun := fun h x => h x - (1 - ε) * (m x * h x + ∑ y, A x y * q y * h y)
      map_add' := fun g h => by
        funext x
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
        ring
      map_smul' := fun c h => by
        funext x
        have : ∑ y, A x y * q y * (c * h y) = c * ∑ y, A x y * q y * h y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
        ring }
  -- the matrix is positive definite
  have definite : ∀ h : V → ℝ, ε * ∑ x, q x * h x ^ 2 ≤ ∑ x, q x * h x * Z h x := by
    intro h
    have key := quadratic_form_le hq hA symm hm union h
    have e : ∑ x, q x * h x * Z h x = ∑ x, q x * h x ^ 2 - (1 - ε) *
        (∑ x, q x * (m x * h x ^ 2) + ∑ x, ∑ y, q x * h x * (A x y * q y * h y)) := by
      rw [mul_add, mul_sum, mul_sum, ← sub_sub, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [Z, LinearMap.coe_mk, AddHom.coe_mk, ← mul_sum]
      ring
    have e' : ∑ x, q x * ((1 - m x) * h x ^ 2) =
        ∑ x, q x * h x ^ 2 - ∑ x, q x * (m x * h x ^ 2) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e]
    nlinarith
  have zero_of_nonpos : ∀ h : V → ℝ, ∑ x, q x * h x * Z h x ≤ 0 → ∀ x, h x = 0 := by
    intro h hle x
    have s0 : ∀ x ∈ univ, 0 ≤ q x * h x ^ 2 := fun x _ => mul_nonneg (hq x).le (sq_nonneg _)
    have : ∑ x, q x * h x ^ 2 = 0 :=
      le_antisymm (by nlinarith [definite h]) (sum_nonneg s0)
    have := (sum_eq_zero_iff_of_nonneg s0).1 this x (mem_univ x)
    simpa [(hq x).ne'] using this
  have inj : Function.Injective Z := by
    refine (injective_iff_map_eq_zero Z).2 fun h hh => funext (zero_of_nonpos h ?_)
    simp [hh]
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 inj 1
  refine ⟨z, fun x => ?_, fun x => congrFun hz x⟩
  -- the negative part of `z` vanishes
  let g : V → ℝ := fun x => max (-z x) 0
  have g0 : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have gz : ∀ x, g x * (z x + g x) = 0 := fun x => by
    obtain h | h := le_total (z x) 0
    · simp [g, max_eq_left (neg_nonneg.2 h)]
    · simp [g, max_eq_right (neg_nonpos.2 h)]
  have pos : ∀ x, 0 ≤ z x + g x := fun x => by linarith [le_max_left (-z x) 0]
  have hg := zero_of_nonpos g ?_ x
  · have : -z x ≤ g x := le_max_left _ _
    linarith
  · refine sum_nonpos fun x _ => ?_
    have h1 : Z z x = 1 := congrFun hz x
    have A0 : ∀ y, 0 ≤ A x y := fun y => by obtain h | h := hA x y <;> simp [h]
    have h2 : Z g x = Z (z + g) x - 1 := by rw [map_add, Pi.add_apply, h1]; ring
    have h3 : 0 ≤ ∑ y, A x y * q y * (z y + g y) :=
      sum_nonneg fun y _ => mul_nonneg (mul_nonneg (A0 y) (hq y).le) (pos y)
    have h4 : g x * Z (z + g) x = -((1 - ε) * (g x * ∑ y, A x y * q y * (z y + g y))) := by
      simp only [Z, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      linear_combination (1 - (1 - ε) * m x) * gz x
    have h5 : g x * Z g x ≤ 0 := by
      rw [h2, mul_sub, h4]
      have := mul_nonneg (sub_nonneg.2 hε1.le) (mul_nonneg (g0 x) h3)
      linarith [g0 x]
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (hq x).le h5

end LinearSystem

variable {α β : Type*} [Fintype α] [Fintype β] {a : α → ℝ} {b : β → ℝ} {R : α → β → Prop}

/-- The densities with respect to independent choices, of a random pair that contains every label
with its prescribed probability, whose square has mean at most `2`. -/
def Densities (a : α → ℝ) (b : β → ℝ) : Set (α → β → ℝ) :=
  {ρ | (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ∑ y, b y * ρ x y = 1) ∧ (∀ y, ∑ x, a x * ρ x y = 1) ∧
    ∑ x, ∑ y, a x * b y * ρ x y ^ 2 ≤ 2}

theorem isCompact_densities (ha : ∀ x, 0 < a x) :
    IsCompact (Densities a b) := by
  have closed : IsClosed (Densities a b) := by
    simp only [Densities, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ (.inter ?_ ?_))
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have box : IsCompact (Set.Icc (0 : α → β → ℝ) fun x _ => (a x)⁻¹) := isCompact_Icc
  refine box.of_isClosed_subset closed fun ρ hρ => ⟨fun x y => hρ.1 x y, fun x y => ?_⟩
  change ρ x y ≤ (a x)⁻¹
  rw [← one_div, le_div_iff₀ (ha x), mul_comm, ← hρ.2.2.1 y]
  exact single_le_sum (f := fun x => a x * ρ x y)
    (fun x _ => mul_nonneg (ha x).le (hρ.1 x y)) (mem_univ x)

open scoped Classical in
/-- For every `ε > 0` there is such a density for which conflicts contribute at most `2 ε`. -/
theorem exists_density (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (sa : ∑ x, a x = 1)
    (sb : ∑ y, b y = 1)
    (union : ∀ x y, R x y → ∑ y' with R x y', b y' + ∑ x' with R x' y, a x' ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ ∈ Densities a b, ∑ x, ∑ y, (if R x y then a x * b y * ρ x y ^ 2 else 0) ≤ 2 * ε := by
  let q : α ⊕ β → ℝ := Sum.elim a b
  let A : α ⊕ β → α ⊕ β → ℝ
    | .inl x, .inr y => if R x y then 1 else 0
    | .inr y, .inl x => if R x y then 1 else 0
    | _, _ => 0
  let m : α ⊕ β → ℝ := fun x => ∑ y, A x y * q y
  have ml : ∀ x, m (.inl x) = ∑ y with R x y, b y := fun x => by
    simp [m, A, q, Fintype.sum_sum_type, sum_filter]
  have mr : ∀ y, m (.inr y) = ∑ x with R x y, a x := fun y => by
    simp [m, A, q, Fintype.sum_sum_type, sum_filter]
  obtain ⟨z, z0, hz⟩ := exists_nonneg_solution (q := q) (A := A) (m := m) (ε := ε)
    (by rintro (x | y) <;> simp [q, ha, hb])
    (by rintro (x | y) (x' | y') <;> simp only [A, true_or] <;> split_ifs <;> simp)
    (by rintro (x | y) (x' | y') <;> rfl) (fun _ => rfl)
    (by
      rintro (x | y) (x' | y') h
      · simp [A] at h
      · have h : R x y' := by by_contra hR; simp [A, hR] at h
        rw [ml, mr]
        exact union x y' h
      · have h : R x' y := by by_contra hR; simp [A, hR] at h
        rw [ml, mr, add_comm]
        exact union x' y h
      · simp [A] at h)
    hε hε1
  -- the two parts of the solution, and the equations they satisfy
  let f : α → ℝ := fun x => z (.inl x)
  let g : β → ℝ := fun y => z (.inr y)
  have f0 : ∀ x, 0 ≤ f x := fun x => z0 _
  have g0 : ∀ y, 0 ≤ g y := fun y => z0 _
  let c : α → β → ℝ := fun x y => if R x y then 1 else 0
  have hf : ∀ x, f x - (1 - ε) * ∑ y, c x y * b y * (f x + g y) = 1 := fun x => by
    have := hz (.inl x)
    simp only [Fintype.sum_sum_type, m, A, q, Sum.elim_inl, Sum.elim_inr, zero_mul,
      sum_const_zero, zero_add] at this
    have e : ∑ y, c x y * b y * (f x + g y) =
        (∑ y, c x y * b y) * f x + ∑ y, c x y * b y * g y := by
      simp only [mul_add, sum_add_distrib, sum_mul]
    rw [e]
    exact this
  have hg : ∀ y, g y - (1 - ε) * ∑ x, c x y * a x * (f x + g y) = 1 := fun y => by
    have := hz (.inr y)
    simp only [Fintype.sum_sum_type, m, A, q, Sum.elim_inl, Sum.elim_inr, zero_mul,
      sum_const_zero, add_zero] at this
    have e : ∑ x, c x y * a x * (f x + g y) =
        (∑ x, c x y * a x) * g y + ∑ x, c x y * a x * f x := by
      simp only [mul_add, sum_add_distrib, sum_mul]
      exact add_comm _ _
    rw [e]
    exact this
  let ζ : ℝ := ∑ x, a x * f x
  have hζ : ζ = ∑ y, b y * g y := by
    have e1 : ∑ x, a x * (f x - (1 - ε) * ∑ y, c x y * b y * (f x + g y)) = 1 := by
      simp only [hf, mul_one, sa]
    have e2 : ∑ y, b y * (g y - (1 - ε) * ∑ x, c x y * a x * (f x + g y)) = 1 := by
      simp only [hg, mul_one, sb]
    have e3 : ∑ x, a x * ((1 - ε) * ∑ y, c x y * b y * (f x + g y)) =
        ∑ y, b y * ((1 - ε) * ∑ x, c x y * a x * (f x + g y)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    simp only [mul_sub, sum_sub_distrib] at e1 e2
    simp only [ζ]
    linarith
  have ζ0 : 0 ≤ ζ := sum_nonneg fun x _ => mul_nonneg (ha x).le (f0 x)
  have ζ1 : 0 < 1 + ζ := by linarith
  let r : α → β → ℝ := fun x y => (f x + g y) / (1 + ζ)
  have r0 : ∀ x y, 0 ≤ r x y := fun x y => div_nonneg (add_nonneg (f0 x) (g0 y)) ζ1.le
  let ρ : α → β → ℝ := fun x y => (1 - (1 - ε) * c x y) * r x y
  have hc : ∀ x y, 0 ≤ 1 - (1 - ε) * c x y ∧ 1 - (1 - ε) * c x y ≤ 1 := fun x y => by
    by_cases h : R x y <;> simp [c, h, hε.le, hε1.le]
  have ρ0 : ∀ x y, 0 ≤ ρ x y := fun x y => mul_nonneg (hc x y).1 (r0 x y)
  have row : ∀ x, ∑ y, b y * ρ x y = 1 := fun x => by
    have e : ∑ y, b y * ρ x y =
        (f x * ∑ y, b y + ∑ y, b y * g y - (1 - ε) * ∑ y, c x y * b y * (f x + g y)) / (1 + ζ) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun y _ => by simp only [ρ, r]; ring
    rw [e, sb, ← hζ, div_eq_one_iff_eq ζ1.ne']
    linarith [hf x]
  have col : ∀ y, ∑ x, a x * ρ x y = 1 := fun y => by
    have e : ∑ x, a x * ρ x y =
        (∑ x, a x * f x + g y * ∑ x, a x - (1 - ε) * ∑ x, c x y * a x * (f x + g y)) / (1 + ζ) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun x _ => by simp only [ρ, r]; ring
    rw [e, sa, div_eq_one_iff_eq ζ1.ne']
    simp only [ζ]
    linarith [hg y]
  have mean : ∑ x, ∑ y, a x * b y * (ρ x y * r x y) ≤ 2 := by
    have e : ∑ x, ∑ y, a x * b y * (ρ x y * r x y) = (ζ + ζ) / (1 + ζ) := by
      have e1 : ∑ x, ∑ y, a x * b y * (ρ x y * r x y) =
          (∑ x, a x * f x * ∑ y, b y * ρ x y + ∑ y, b y * g y * ∑ x, a x * ρ x y) / (1 + ζ) := by
        simp only [mul_sum]
        rw [sum_comm (f := fun y x => b y * g y * (a x * ρ x y)), ← sum_add_distrib, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun y _ => by simp only [r]; ring
      simp only [row, col, mul_one] at e1
      rw [e1, ← hζ]
    rw [e, div_le_iff₀ ζ1]
    linarith
  refine ⟨ρ, ⟨ρ0, row, col, le_trans ?_ mean⟩, ?_⟩
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (ha x) (hb y)).le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (r0 x y) (hc x y).2) (ρ0 x y)
  · calc ∑ x, ∑ y, (if R x y then a x * b y * ρ x y ^ 2 else 0)
        ≤ ∑ x, ∑ y, ε * (a x * b y * (ρ x y * r x y)) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          have := mul_nonneg hε.le
            (mul_nonneg (mul_pos (ha x) (hb y)).le (mul_nonneg (ρ0 x y) (r0 x y)))
          by_cases h : R x y
          · rw [ite_eq_left h]
            refine le_of_eq ?_
            simp only [ρ, c, ite_eq_left h]
            ring
          · rwa [ite_eq_right h]
      _ ≤ 2 * ε := by
          simp only [← mul_sum]
          nlinarith

open scoped Classical in
/-- **Two rows.** Under the union condition there is a random pair without conflict that contains
every label with its prescribed probability, and whose density `ρ` with respect to independent
choices satisfies `E ρ ^ 2 ≤ 2`. -/
theorem exists_conflict_free_density (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (sa : ∑ x, a x = 1)
    (sb : ∑ y, b y = 1)
    (union : ∀ x y, R x y → ∑ y' with R x y', b y' + ∑ x' with R x' y, a x' ≤ 1) :
    ∃ ρ ∈ Densities a b, ∀ x y, R x y → ρ x y = 0 := by
  let F : (α → β → ℝ) → ℝ := fun ρ => ∑ x, ∑ y, if R x y then a x * b y * ρ x y ^ 2 else 0
  have cont : Continuous F := by
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    split_ifs <;> fun_prop
  obtain ⟨ρ₁, h₁, -⟩ := exists_density ha hb sa sb union one_half_pos one_half_lt_one
  obtain ⟨ρ, hρ, least⟩ := (isCompact_densities ha).exists_isMinOn ⟨ρ₁, h₁⟩ cont.continuousOn
  have term : ∀ x y, 0 ≤ if R x y then a x * b y * ρ x y ^ 2 else 0 := fun x y => by
    have := mul_nonneg (mul_pos (ha x) (hb y)).le (sq_nonneg (ρ x y))
    split_ifs <;> simp [this]
  have small : F ρ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ρ', h', hF⟩ := exists_density ha hb sa sb union (ε := min (δ / 2) (1 / 2))
      (by positivity) ((min_le_right _ _).trans_lt one_half_lt_one)
    calc F ρ ≤ F ρ' := least h'
      _ ≤ 2 * min (δ / 2) (1 / 2) := hF
      _ ≤ 0 + δ := by linarith [min_le_left (δ / 2) (1 / 2)]
  refine ⟨ρ, hρ, fun x y hxy => ?_⟩
  have h1 : (if R x y then a x * b y * ρ x y ^ 2 else 0) ≤ F ρ :=
    (single_le_sum (f := fun y => if R x y then a x * b y * ρ x y ^ 2 else 0)
      (fun y _ => term x y) (mem_univ y)).trans
    (single_le_sum (f := fun x => ∑ y, if R x y then a x * b y * ρ x y ^ 2 else 0)
      (fun x _ => sum_nonneg fun y _ => term x y) (mem_univ x))
  rw [ite_eq_left hxy] at h1
  have := (mul_nonneg_iff_of_pos_left (mul_pos (ha x) (hb y))).2 (sq_nonneg (ρ x y))
  have h2 : a x * b y * ρ x y ^ 2 = 0 := le_antisymm (h1.trans small) this
  simpa [(ha x).ne', (hb y).ne'] using h2

/-- The relative entropy of such a law with respect to independent choices is at most `log 2`. -/
theorem relative_entropy_le (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (sa : ∑ x, a x = 1)
    {ρ : α → β → ℝ} (hρ : ρ ∈ Densities a b) :
    ∑ x, ∑ y, a x * b y * (ρ x y * Real.log (ρ x y)) ≤ Real.log 2 := by
  have bound : ∀ t : ℝ, 0 ≤ t → t * Real.log t ≤ t ^ 2 / 2 + (Real.log 2 - 1) * t := by
    intro t ht
    obtain rfl | ht := ht.eq_or_lt
    · simp
    · have := Real.log_le_sub_one_of_pos (half_pos ht)
      rw [Real.log_div ht.ne' two_ne_zero] at this
      nlinarith
  have total : ∑ x, ∑ y, a x * b y * ρ x y = 1 := by
    simp only [mul_assoc, ← mul_sum, hρ.2.1, mul_one, sa]
  calc ∑ x, ∑ y, a x * b y * (ρ x y * Real.log (ρ x y))
      ≤ ∑ x, ∑ y, (a x * b y * ρ x y ^ 2 / 2 + (Real.log 2 - 1) * (a x * b y * ρ x y)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        have := mul_le_mul_of_nonneg_left (bound _ (hρ.1 x y)) (mul_pos (ha x) (hb y)).le
        linarith
    _ = (∑ x, ∑ y, a x * b y * ρ x y ^ 2) / 2 + (Real.log 2 - 1) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, total, mul_one]
    _ ≤ Real.log 2 := by linarith [hρ.2.2.2]

/-- Two classes with weight `1 / 2` in each row show that `log 2` is best possible: every density
that vanishes on the conflicts has relative entropy `log 2`. -/
theorem relative_entropy_eq_log_two {ρ : Bool → Bool → ℝ} (conflict : ∀ x, ρ x x = 0)
    (row : ∀ x, ∑ y, 1 / 2 * ρ x y = 1) :
    ∑ x, ∑ y, 1 / 2 * (1 / 2) * (ρ x y * Real.log (ρ x y)) = Real.log 2 := by
  have h1 := row true
  have h2 := row false
  simp only [Fintype.sum_bool, conflict] at h1 h2 ⊢
  rw [show ρ true false = 2 by linarith, show ρ false true = 2 by linarith]
  ring

end EqualRows
