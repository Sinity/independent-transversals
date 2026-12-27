module
public import Check
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

abbrev V (L : R → Type*) := Σ i, L i

def I (m : V L → ℝ) (i : R) (f : V L → ℝ) := ∑ a, m ⟨i,a⟩ * f ⟨i,a⟩
def r (G : SimpleGraph (V L)) (m : V L → ℝ) (x : V L) (j : R) :=
  I m j (conflict G x)
def deg (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) (x : V L) :=
  ∑ j ∈ S, r G m x j
def d (e : R → R → ℝ) (S : Finset R) (i : R) := ∑ j ∈ S, e i j
def E (e : R → R → ℝ) (S : Finset R) := (∑ i ∈ S, d e S i) / 2
def c (t : ℝ) := t - t^2
def C (a b : ℝ) := a + b - a*b
def rest (S : Finset R) (i j : R) := (S.erase i).erase j
def J (G : SimpleGraph (V L)) (m : V L → ℝ) (i j : R) (f : V L → V L → ℝ) :=
  I m i fun x ↦ I m j fun y ↦ conflict G x y * f x y
def corr (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) (i j : R) :=
  J G m i j fun x y ↦ C (deg G m (rest S i j) x) (deg G m (rest S i j) y)
def loss (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) (i j : R) :=
  J G m i j fun x y ↦ (1-deg G m S x) + (1-deg G m S y)

theorem Iadd (i : R) (f g : V L → ℝ) :
    I m i (fun x ↦ f x + g x) = I m i f + I m i g := by simp [I,mul_add,sum_add_distrib]
theorem Isub (i : R) (f g : V L → ℝ) :
    I m i (fun x ↦ f x - g x) = I m i f - I m i g := by simp [I,mul_sub,sum_sub_distrib]
theorem Il (i : R) (t : ℝ) (f : V L → ℝ) :
    I m i (fun x ↦ t * f x) = t * I m i f := by
  simp only [I,mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
theorem Ir (i : R) (t : ℝ) (f : V L → ℝ) :
    I m i (fun x ↦ f x * t) = I m i f * t := by simp [I,sum_mul,mul_assoc]
theorem Ic (sys : IsSystem G m) (i : R) (t : ℝ) :
    I m i (fun _ ↦ t) = 2*t := by rw [I, ← sum_mul,sys.rows]
theorem Isum {α : Type*} (i : R) (s : Finset α) (f : α → V L → ℝ) :
    I m i (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, I m i (f j) := by
  simp only [I,mul_sum]; rw [sum_comm]
theorem Icomm (i j : R) (f : V L → V L → ℝ) :
    I m i (fun x ↦ I m j (f x)) = I m j fun y ↦ I m i fun x ↦ f x y := by
  simp only [I,mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
theorem Imono (sys : IsSystem G m) (i : R) {f g : V L → ℝ}
    (h : ∀ a : L i, f ⟨i,a⟩ ≤ g ⟨i,a⟩) : I m i f ≤ I m i g :=
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (sys.nonneg _)
theorem Ilink (i j : R) : I m i (fun x ↦ r G m x j) = link G m i j := by
  simp only [I,r,link,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
theorem Ideg (i : R) : I m i (deg G m S) = d (link G m) S i := by
  unfold deg d; rw [Isum]; simp only [Ilink]
theorem self_r (x : V L) : r G m x x.1 = 0 := by simp [r,I,conflict]
theorem r0 (sys : IsSystem G m) (x : V L) (i : R) : 0 ≤ r G m x i :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sys.nonneg _) (conflict_nonneg _ _)
theorem deg0 (sys : IsSystem G m) (S : Finset R) (x : V L) : 0 ≤ deg G m S x :=
  sum_nonneg fun _ _ ↦ r0 sys _ _
theorem deg1 (sys : IsSystem G m) (S : Finset R) (x : V L) : deg G m S x ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ ↦ r0 sys x j)).trans ?_
  simpa only [Fintype.sum_sigma,r,I,mul_comm (conflict G _ _)] using sys.load x
theorem d2 (sys : IsSystem G m) (S : Finset R) (i : R) : d (link G m) S i ≤ 2 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ ↦ link_nonneg sys.nonneg i j)).trans
    (sum_link_le sys.nonneg sys.rows sys.load i)
theorem corr_symm (S : Finset R) (i j : R) : corr G m S i j = corr G m S j i := by
  unfold corr J rest
  rw [Icomm, erase_right_comm]
  congr 1; funext y; congr 1; funext x; rw [conflict_symm]; unfold C; ring
theorem diag (i : R) : corr G m S i i = 0 ∧ loss G m S i i = 0 := by
  simp [corr,loss,J,I,conflict]
theorem Jmono (sys : IsSystem G m) (i j : R) {f g : V L → V L → ℝ}
    (h : ∀ a : L i, ∀ b : L j, f ⟨i,a⟩ ⟨j,b⟩ ≤ g ⟨i,a⟩ ⟨j,b⟩) :
    J G m i j f ≤ J G m i j g :=
  Imono sys i fun a ↦ Imono sys j fun b ↦ mul_le_mul_of_nonneg_left (h a b) (conflict_nonneg _ _)
theorem J0 (sys : IsSystem G m) (i j : R) {f : V L → V L → ℝ}
    (h : ∀ x y, 0 ≤ f x y) : 0 ≤ J G m i j f := by
  simpa [J,I] using Jmono sys i j (f := fun _ _ ↦ 0) (g := f) fun _ _ ↦ h _ _
theorem corr0 (sys : IsSystem G m) (S : Finset R) (i j : R) : 0 ≤ corr G m S i j :=
  J0 sys i j fun x y ↦ by
    unfold C
    linarith [mul_le_of_le_one_right (deg0 sys (rest S i j) x) (deg1 sys (rest S i j) y),
      deg0 sys (rest S i j) y]
theorem loss0 (sys : IsSystem G m) (S : Finset R) (i j : R) : 0 ≤ loss G m S i j :=
  J0 sys i j fun x y ↦ add_nonneg (sub_nonneg.mpr (deg1 sys S x)) (sub_nonneg.mpr (deg1 sys S y))
end Five
