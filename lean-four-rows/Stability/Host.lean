import ThreeRows.Statement
import Stability.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Four rows, stability: from a system to the inequalities

All sums run over the choices `x` of one label from each of the four rows. Since every row has
weight `2`, a sum over the labels of one row can be averaged over the choices (`mean_update`).
-/

noncomputable section
namespace FourStability
open Finset ThreeRows Function
open scoped Classical

set_option linter.unusedSectionVars false

universe u
variable {V : Fin 4 → Type u} [∀ i, Fintype (V i)]
variable (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ)

/-- `1` for a conflict between different rows, otherwise `0`. -/
def adj (u v : Σ i, V i) : ℝ := if v.1 ≠ u.1 ∧ G.Adj u v then 1 else 0

/-- The conflict of the labels of the rows `i`, `j` in the choice `x`. -/
def r (i j : Fin 4) (x : ∀ i, V i) : ℝ := adj G ⟨i, x i⟩ ⟨j, x j⟩

/-- The load in row `j` of the label of row `i`. -/
def ld (i j : Fin 4) (x : ∀ i, V i) : ℝ := ∑ v : V j, μ ⟨j, v⟩ * adj G ⟨i, x i⟩ ⟨j, v⟩

/-- The mass in row `k` in conflict with both labels of the rows `i`, `j`. -/
def com (i j k : Fin 4) (x : ∀ i, V i) : ℝ :=
  ∑ v : V k, μ ⟨k, v⟩ * (adj G ⟨i, x i⟩ ⟨k, v⟩ * adj G ⟨j, x j⟩ ⟨k, v⟩)

/-- The weight of a choice. -/
def wt (x : ∀ i, V i) : ℝ := ∏ i, μ ⟨i, x i⟩

/-- The sum over all choices, weighted. -/
def mean (f : (∀ i, V i) → ℝ) : ℝ := ∑ x, wt μ x * f x

variable {G μ}

theorem adj_symm (u v : Σ i, V i) : adj G u v = adj G v u := by
  unfold adj
  simp only [G.adj_comm u v, ne_comm (a := v.1)]

theorem r_symm (i j : Fin 4) (x : ∀ i, V i) : r G i j x = r G j i x := adj_symm _ _

theorem adj_cases (u v : Σ i, V i) : adj G u v = 0 ∨ adj G u v = 1 := by
  unfold adj
  split_ifs <;> simp

theorem adj_nonneg (u v : Σ i, V i) : 0 ≤ adj G u v := by
  rcases adj_cases (G := G) u v with h | h <;> simp [h]

theorem adj_le (u v : Σ i, V i) : adj G u v ≤ 1 := by
  rcases adj_cases (G := G) u v with h | h <;> simp [h]

theorem mean_add (f g : (∀ i, V i) → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (f g : (∀ i, V i) → ℝ) :
    mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (c : ℝ) (f : (∀ i, V i) → ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem mean_mono (h0 : ∀ v, 0 ≤ μ v) {f g : (∀ i, V i) → ℝ} (h : ∀ x, f x ≤ g x) :
    mean μ f ≤ mean μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => h0 _)

theorem wt_update (x : ∀ i, V i) (k : Fin 4) (v : V k) :
    wt μ (update x k v) * μ ⟨k, x k⟩ = wt μ x * μ ⟨k, v⟩ := by
  unfold wt
  rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k fun i => μ ⟨i, x i⟩]
  have h : ∏ i ∈ ({k} : Finset (Fin 4))ᶜ, μ ⟨i, update x k v i⟩ =
      ∏ i ∈ ({k} : Finset (Fin 4))ᶜ, μ ⟨i, x i⟩ :=
    prod_congr rfl fun i hi => by rw [update_of_ne (by simpa using hi)]
  rw [h, update_self]
  ring

/-- Averaging over the labels of one row. -/
theorem mean_update (h2 : ∀ i, rowWeight μ i = 2) (k : Fin 4) (f : (∀ i, V i) → ℝ) :
    mean μ (fun x => ∑ v : V k, μ ⟨k, v⟩ * f (update x k v)) = 2 * mean μ f := by
  have e : ∑ p : (∀ i, V i) × V k, wt μ p.1 * (μ ⟨k, p.2⟩ * f (update p.1 k p.2)) =
      ∑ p : (∀ i, V i) × V k, wt μ p.1 * (μ ⟨k, p.2⟩ * f p.1) := by
    refine Fintype.sum_equiv
      ⟨fun p => (update p.1 k p.2, p.1 k), fun p => (update p.1 k p.2, p.1 k),
        fun p => by simp, fun p => by simp⟩ _ _ fun p => ?_
    change _ = wt μ (update p.1 k p.2) * (μ ⟨k, p.1 k⟩ * f (update p.1 k p.2))
    linear_combination -(f (update p.1 k p.2)) * wt_update (μ := μ) p.1 k p.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  unfold mean
  simp only [mul_sum]
  rw [e, ← h2 k, rowWeight]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun v _ => by ring

/-- `f` does not depend on the label of row `k`. -/
def Free (k : Fin 4) (f : (∀ i, V i) → ℝ) : Prop := ∀ x v, f (update x k v) = f x

theorem mean_r (h2 : ∀ i, rowWeight μ i = 2) {i j : Fin 4} (h : i ≠ j)
    {g : (∀ i, V i) → ℝ} (hg : Free j g) :
    mean μ (fun x => r G i j x * g x) = mean μ (fun x => ld G μ i j x * g x) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, ← mean_update h2 j]
  refine congrArg _ (funext fun x => ?_)
  simp only [hg x, r, ld, update_self, update_of_ne h, sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem mean_com (h2 : ∀ i, rowWeight μ i = 2) {i j k : Fin 4} (hi : i ≠ k) (hj : j ≠ k)
    {g : (∀ i, V i) → ℝ} (hg : Free k g) :
    mean μ (fun x => r G i k x * r G j k x * g x) =
      mean μ (fun x => com G μ i j k x * g x) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, ← mean_update h2 k]
  refine congrArg _ (funext fun x => ?_)
  simp only [hg x, r, com, update_self, update_of_ne hi, update_of_ne hj, sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem Free.mul {k : Fin 4} {f g : (∀ i, V i) → ℝ} (hf : Free k f) (hg : Free k g) :
    Free k (fun x => f x * g x) := fun x v => by simp only [hf x v, hg x v]

theorem free_r {i j k : Fin 4} (hi : i ≠ k) (hj : j ≠ k) : Free k (r G i j) := fun x v => by
  simp only [r, update_of_ne hi, update_of_ne hj]

theorem free_ld {i j k : Fin 4} (hi : i ≠ k) : Free k (ld G μ i j) := fun x v => by
  simp only [ld, update_of_ne hi]

theorem free_com {i j l k : Fin 4} (hi : i ≠ k) (hj : j ≠ k) :
    Free k (com G μ i j l) := fun x v => by
  simp only [com, update_of_ne hi, update_of_ne hj]

theorem free_const (k : Fin 4) (c : ℝ) : Free (V := V) k (fun _ => c) := fun _ _ => rfl

theorem mean_one (h2 : ∀ i, rowWeight μ i = 2) : mean μ (fun _ => 1) = 16 := by
  unfold mean wt
  simp only [mul_one]
  rw [← Fintype.prod_sum fun i v => μ ⟨i, v⟩]
  simp only [rowWeight] at h2
  simp only [h2]
  norm_num

theorem mean_const (h2 : ∀ i, rowWeight μ i = 2) (c : ℝ) : mean μ (fun _ => c) = 16 * c := by
  have := mean_mul (μ := μ) c (fun _ => 1)
  simp only [mul_one, mean_one h2] at this
  linarith

/-- The mass of the conflicts between the rows `i` and `j`. -/
def link (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (i j : Fin 4) : ℝ :=
  ∑ u : V i, ∑ v : V j, μ ⟨i, u⟩ * μ ⟨j, v⟩ * adj G ⟨i, u⟩ ⟨j, v⟩

theorem link_symm (i j : Fin 4) : link G μ i j = link G μ j i := by
  unfold link
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [adj_symm]; ring

theorem mean_ld (h2 : ∀ i, rowWeight μ i = 2) (i j : Fin 4)
    {g : (∀ i, V i) → ℝ} (hg : Free i g) :
    mean μ (fun x => ld G μ i j x * g x) = link G μ i j * mean μ g / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, ← mean_update h2 i, ← mean_mul]
  refine congrArg _ (funext fun x => ?_)
  simp only [hg x, ld, link, update_self, sum_mul, mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

end FourStability
end
