module
public import Budget
@[expose] public section
noncomputable section
namespace SixSlack
open Finset TwoInequalities Five
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ} {S : Finset R}

theorem loss_symm (S : Finset R) (i j : R) :
    loss G m S i j = loss G m S j i := by
  rw [loss_eq, loss_eq S j i, add_comm]

/-- (1) on an arbitrary subset. The double sum counts each pair twice
by loss_symm, with zero diagonal by Five.diag. -/
theorem one (sys : IsSystem G m) (S : Finset R) :
    (∀ i ∈ S, ∀ j ∈ S,
      max 0 (linkMass G m i j * (1 - linkMass G m i j) - loss G m S i j)
        ≤ corr G m S i j) ∧
    (∑ i ∈ S, ∑ j ∈ S, loss G m S i j) / 2 ≤
      ∑ i ∈ S, ((2 - d (linkMass G m) S i) - (2 - d (linkMass G m) S i)^2 / 2) := by
  rw [linkMass_eq]
  constructor
  · intro i hi j hj
    refine max_le (corr0 sys S i j) ?_
    have h := credit sys hi hj
    unfold c at h
    linarith only [h]
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    refine (loss_bound sys S).trans_eq ?_
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

/-- On deletion the restricted deficit gains exactly the missing link. -/
theorem deletion (sys : IsSystem G m) (r : R) :
    (∑ i ∈ univ.erase r, ∑ j ∈ univ.erase r, loss G m (univ.erase r) i j) / 2 ≤
    ∑ i ∈ univ.erase r, ((2 - d (link G m) univ i + link G m r i) -
      (2 - d (link G m) univ i + link G m r i)^2 / 2) := by
  have h := (one sys (univ.erase r)).2
  rw [linkMass_eq] at h
  refine h.trans_eq (sum_congr rfl fun i _ ↦ ?_)
  unfold d
  rw [sum_erase_eq_sub (mem_univ r), link_symm r i]
  ring

/-- Keep the full heavy bonus when eliminating the label integrals. -/
theorem heavy (sys : IsSystem G m) {i j : R} (hi : i ∈ S) (hj : j ∈ S) :
    c (link G m i j) + link G m i j * max 0 (link G m i j - 1) ≤
      corr G m S i j + loss G m S i j := by
  rcases le_total (link G m i j) 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero]
    exact credit sys hi hj
  · rw [max_eq_right (sub_nonneg.mpr h)]
    unfold c
    linarith only [corr0 sys S i j, loss0 sys S i j]

theorem summed (sys : IsSystem G m) (S : Finset R) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, (c (link G m i j) +
      link G m i j * max 0 (link G m i j - 1))) / 2 -
      (∑ i ∈ S, (d (link G m) S i - (d (link G m) S i)^2 / 2)) ≤
    (∑ i ∈ S, ∑ j ∈ S.erase i, corr G m S i j) / 2 := by
  have h := sum_le_sum (s := S) fun i hi ↦
    sum_le_sum (s := S.erase i) fun j hj ↦ heavy sys hi (mem_of_mem_erase hj)
  have he : (∑ i ∈ S, ∑ j ∈ S.erase i, loss G m S i j) =
      ∑ i ∈ S, ∑ j ∈ S, loss G m S i j := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_erase_eq_sub hi, (diag i).2, sub_zero]
  rw [show (∑ i ∈ S, ∑ j ∈ S.erase i, (corr G m S i j + loss G m S i j)) =
      (∑ i ∈ S, ∑ j ∈ S.erase i, corr G m S i j) +
      (∑ i ∈ S, ∑ j ∈ S.erase i, loss G m S i j) by simp only [sum_add_distrib], he] at h
  linarith only [h, loss_bound sys S]

/-- Exact rowwise Cauchy remainder, including labels of mass zero. -/
theorem variance (sys : IsSystem G m) (S : Finset R) (i : R) :
    let t := d (link G m) S i
    (∑ j ∈ S, side G m S i j) + I m i (fun x ↦ (deg G m S x - t/2)^2) =
      t - t^2/2 := by
  intro t
  unfold side
  rw [← Isum]
  simp only [← sum_mul]
  change I m i (fun x ↦ deg G m S x * (1 - deg G m S x)) + _ = _
  rw [← Iadd]
  have eq (z : ℝ) : z * (1-z) + (z-t/2)^2 = z*(1-t) + t^2/4 := by ring
  simp only [eq]
  rw [Iadd i (fun x ↦ deg G m S x * (1-t)) (fun _ ↦ t^2/4), Ir, Ideg, Ic sys]
  unfold t
  ring

namespace Boundary
abbrev Lab (_ : Fin 6) := Unit
def mass (_ : V Lab) : ℝ := 2

/-- All six rows free. Both bounds are attained on every deletion. -/
theorem free (r : Fin 6) :
    IsSystem ⊥ mass ∧
    ∀ i j : Fin 6, linkMass ⊥ mass i j = 0 ∧
      corr ⊥ mass (univ.erase r) i j = 0 ∧ loss ⊥ mass (univ.erase r) i j = 0 ∧
      2 - d (linkMass ⊥ mass) (univ.erase r) i = 2 := by
  constructor
  · refine ⟨fun _ ↦ by norm_num [mass], fun i ↦ ?_, fun v ↦ ?_⟩
    · simp [Lab, mass]
    · simp
  · intro i j
    simp [linkMass, corr, loss, J, I, FreeLabel.conflict, d]
end Boundary

#check one
#print axioms one
#print axioms loss_symm
#print axioms deletion
#print axioms variance
#print axioms heavy
#print axioms summed
#print axioms Boundary.free
end SixSlack
