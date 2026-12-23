module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Means over independent labels

`mean w f` is the mean of `f x` if one label `x r` is chosen from each row `r`, independently and
with the probabilities `w`. One row can be chosen again (`mean_update`), and rows that do not matter
can be dropped (`mean_comp`). `prod_mean_le` is Chebyshev's inequality for several functions that
all increase in the same direction.
-/

noncomputable section
open Finset
namespace NestedHalves

section
variable {R : Type*} [Fintype R] [DecidableEq R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ}

/-- The mean of `f x` for independent labels `x r` with probabilities `w`. -/
def mean (w : (Σ r, L r) → ℝ) (f : (∀ r, L r) → ℝ) : ℝ := ∑ x, (∏ r, w ⟨r, x r⟩) * f x

theorem mean_mono (h0 : ∀ v, 0 ≤ w v) {f g : (∀ r, L r) → ℝ} (h : ∀ x, f x ≤ g x) :
    mean w f ≤ mean w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => h0 _)

theorem mean_const_mul (c : ℝ) (f : (∀ r, L r) → ℝ) :
    mean w (fun x => c * f x) = c * mean w f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Choosing the label of row `i` again. -/
theorem mean_update (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (i : R) (f : (∀ r, L r) → ℝ) :
    mean w (fun x => ∑ a, w ⟨i, a⟩ * f (Function.update x i a)) = mean w f := by
  let e : (∀ r, L r) × L i → (∀ r, L r) × L i := fun z => (Function.update z.1 i z.2, z.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x, a⟩
    simp [e]
  let F : (∀ r, L r) × L i → ℝ := fun z => (∏ r, w ⟨r, z.1 r⟩) * w ⟨i, z.2⟩
  have hF : ∀ z, F (e z) = F z := by
    rintro ⟨x, a⟩
    have h : ∏ r ∈ univ.erase i, w ⟨r, Function.update x i a r⟩ =
        ∏ r ∈ univ.erase i, w ⟨r, x r⟩ :=
      prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]
    simp only [F, e]
    rw [← mul_prod_erase univ (fun r => w ⟨r, Function.update x i a r⟩) (mem_univ i),
      ← mul_prod_erase univ (fun r => w ⟨r, x r⟩) (mem_univ i), h, Function.update_self]
    ring
  have h : ∑ z, F z * f (Function.update z.1 i z.2) = ∑ z, F z * f z.1 := by
    rw [← Equiv.sum_comp he.toPerm fun z => F z * f z.1]
    refine sum_congr rfl fun z _ => ?_
    change _ = F (e z) * f (e z).1
    rw [hF]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  unfold mean
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (h.trans (sum_congr rfl fun x _ => ?_))
  · rw [mul_sum]
    exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  · simp only [F]
    rw [← sum_mul, ← mul_sum, h1, mul_one]

/-- Only the rows `e j` matter. -/
theorem mean_comp (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) {K : Type*} [Fintype K] [DecidableEq K]
    {e : K → R} (he : Function.Injective e) (g : (∀ j, L (e j)) → ℝ) :
    mean w (fun x => g fun j => x (e j)) =
      mean (L := fun j => L (e j)) (fun v => w ⟨e v.1, v.2⟩) g := by
  classical
  let p : R → Prop := fun r => r ∈ Set.range e
  let E : (∀ r, L r) ≃ (∀ j, L (e j)) × (∀ r : {r // ¬p r}, L r) :=
    (Equiv.piEquivPiSubtypeProd p L).trans (Equiv.prodCongr
      (Equiv.piCongrLeft (fun r : {r // p r} => L r) (Equiv.ofInjective e he)).symm
      (Equiv.refl _))
  have rest : ∑ z : ∀ r : {r // ¬p r}, L r, ∏ r : {r // ¬p r}, w ⟨r, z r⟩ = 1 := by
    rw [← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun (r : {r // ¬p r}) (a : L r) => w ⟨r, a⟩]
    exact prod_eq_one fun r _ => h1 r
  have split : ∀ x : ∀ r, L r, ∏ r, w ⟨r, x r⟩ =
      (∏ j, w ⟨e j, x (e j)⟩) * ∏ r : {r // ¬p r}, w ⟨r, x r⟩ := fun x => by
    rw [← Fintype.prod_subtype_mul_prod_subtype p fun r => w ⟨r, x r⟩]
    congr 1
    exact (Equiv.prod_comp (Equiv.ofInjective e he) fun r : {r // p r} => w ⟨r, x r⟩).symm
  unfold mean
  rw [Fintype.sum_equiv E _ (fun q => ((∏ j, w ⟨e j, q.1 j⟩) * g q.1) *
    ∏ r : {r // ¬p r}, w ⟨r, q.2 r⟩) fun x => by rw [split x, mul_right_comm]; rfl]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← mul_sum, rest, mul_one]

end

/-! ## Chebyshev's inequality -/

variable {α β : Type*} {s : Finset α} {p : α → ℝ}

theorem mul_mean_le (p0 : ∀ a ∈ s, 0 ≤ p a) (p1 : ∑ a ∈ s, p a = 1) {f g : α → ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ (f a - f b) * (g a - g b)) :
    (∑ a ∈ s, p a * f a) * ∑ a ∈ s, p a * g a ≤ ∑ a ∈ s, p a * (f a * g a) := by
  have h2 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, p a * p b * ((f a - f b) * (g a - g b)) :=
    sum_nonneg fun a ha => sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg (p0 a ha) (p0 b hb)) (h a ha b hb)
  have e : ∀ a b, p a * p b * ((f a - f b) * (g a - g b)) = p a * (f a * g a) * p b -
      p a * f a * (p b * g b) - p a * g a * (p b * f b) + p a * (p b * (f b * g b)) :=
    fun a b => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, p1, mul_one, one_mul] at h2
  linarith

/-- **Chebyshev's inequality** for the functions `f j`, `j ∈ J`. -/
theorem prod_mean_le (p0 : ∀ a ∈ s, 0 ≤ p a) (p1 : ∑ a ∈ s, p a = 1) {f : β → α → ℝ}
    (f0 : ∀ j a, 0 ≤ f j a)
    (h : ∀ a ∈ s, ∀ b ∈ s, (∀ j, f j a ≤ f j b) ∨ ∀ j, f j b ≤ f j a) (J : Finset β) :
    ∏ j ∈ J, ∑ a ∈ s, p a * f j a ≤ ∑ a ∈ s, p a * ∏ j ∈ J, f j a := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [p1]
  | insert j J hj ih =>
    simp only [prod_insert hj]
    refine (mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun a ha => mul_nonneg (p0 a ha) (f0 j a))).trans (mul_mean_le p0 p1 ?_)
    intro a ha b hb
    rcases h a ha b hb with h | h
    · have h2 := prod_le_prod₀ (s := J) (fun j _ => f0 j a) fun j _ => h j
      linarith [mul_nonneg (sub_nonneg.mpr (h j)) (sub_nonneg.mpr h2)]
    · have h2 := prod_le_prod₀ (s := J) (fun j _ => f0 j b) fun j _ => h j
      linarith [mul_nonneg (sub_nonneg.mpr (h j)) (sub_nonneg.mpr h2)]

end NestedHalves
