module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random labels and conflicts, with colored rows

Adapted from `FewRows.Sample`. A weighted conflict graph has labels `V`, sorted into rows `R` of total
weight `1`, and every label is in conflict with labels of total weight at most `1 / 2`. We draw labels
`y p` independently for all places `p`. The row of the place `p` is `ρ p`, up to a permutation of the
rows that preserves their colors. `mean` sums a function of `y` over these permutations and all draws.

* `ConflictGraph.mean_comp`: the mean does not change if the places are permuted along a
  color-preserving permutation of the rows.
-/

@[expose] public section

open Finset

namespace SevenRows

/-- Labels with weights in rows of total weight `1`. The function `c` is `1` for two labels in
conflict and `0` otherwise. Every label is in conflict with weight at most `1 / 2`. -/
structure ConflictGraph (V R : Type*) [Fintype V] [DecidableEq R] where
  row : V → R
  color : R → ℕ
  weight : V → ℝ
  c : V → V → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  sum_row : ∀ r, ∑ v, (if row v = r then weight v else 0) = 1
  c_eq : ∀ u v, c u v = 0 ∨ c u v = 1
  c_symm : ∀ u v, c u v = c v u
  sum_c_le : ∀ u, ∑ v, weight v * c u v ≤ 1 / 2

namespace ConflictGraph

variable {V R P : Type*} [Fintype V] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  (G : ConflictGraph V R) (ρ : P → R)

/-- The probability of `v` in row `r`. -/
noncomputable def prob (r : R) (v : V) : ℝ := if G.row v = r then G.weight v else 0

/-- The probability of the draw `y`, if the place `p` lies in the row `π (ρ p)`. -/
noncomputable def drawProb (π : Equiv.Perm R) (y : P → V) : ℝ := ∏ p, G.prob (π (ρ p)) (y p)

/-- The permutations of the rows that preserve the colors. -/
def perms : Finset (Equiv.Perm R) := {π | ∀ r, G.color (π r) = G.color r}

/-- The sum of the expectations of `f` over all color-preserving permutations of the rows. -/
noncomputable def mean (f : (P → V) → ℝ) : ℝ := ∑ π ∈ G.perms, ∑ y, G.drawProb ρ π y * f y

omit [Fintype R] [Fintype P] [DecidableEq P] in
lemma prob_nonneg (r : R) (v : V) : 0 ≤ G.prob r v := by
  unfold prob; split_ifs; exacts [G.weight_nonneg v, le_rfl]

omit [Fintype R] [DecidableEq P] in
lemma drawProb_nonneg (π : Equiv.Perm R) (y : P → V) : 0 ≤ G.drawProb ρ π y :=
  prod_nonneg fun _ _ ↦ G.prob_nonneg _ _

omit [Fintype R] [Fintype P] [DecidableEq P] in
lemma sum_prob (r : R) : ∑ v, G.prob r v = 1 := G.sum_row r

lemma mean_add (f g : (P → V) → ℝ) :
    G.mean ρ (fun y ↦ f y + g y) = G.mean ρ f + G.mean ρ g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_mul_left (a : ℝ) (f : (P → V) → ℝ) :
    G.mean ρ (fun y ↦ a * f y) = a * G.mean ρ f := by
  simp only [mean, mul_sum, mul_left_comm]

lemma mem_perms {π : Equiv.Perm R} : π ∈ G.perms ↔ ∀ r, G.color (π r) = G.color r := by
  simp [perms]

/-- Reindex a sum over the color-preserving permutations. -/
lemma sum_perms_mul {M : Type*} [AddCommMonoid M] {τ : Equiv.Perm R} (hτ : τ ∈ G.perms)
    (f : Equiv.Perm R → M) : ∑ π ∈ G.perms, f (π * τ) = ∑ π ∈ G.perms, f π := by
  have hτ : ∀ r, G.color (τ r) = G.color r := G.mem_perms.mp hτ
  refine sum_equiv (Equiv.mulRight τ) (fun π ↦ ?_) fun π _ ↦ rfl
  simp only [mem_perms, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
  refine ⟨fun h r ↦ (h _).trans (hτ r), fun h r ↦ ?_⟩
  have := h (τ.symm r)
  have e := hτ (τ.symm r)
  rw [Equiv.apply_symm_apply] at this e
  exact this.trans e.symm

variable {ρ} in
lemma mean_comp {ρ' : P → R} (σ : Equiv.Perm P) {τ : Equiv.Perm R} (hτ : τ ∈ G.perms)
    (h : ∀ p, ρ' (σ p) = τ (ρ p)) (f : (P → V) → ℝ) :
    G.mean ρ' (fun y ↦ f (y ∘ σ)) = G.mean ρ f := by
  unfold mean
  rw [← G.sum_perms_mul hτ fun π ↦ ∑ y, G.drawProb ρ π y * f y]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [← (σ.arrowCongr (Equiv.refl V)).sum_comp (fun y ↦ G.drawProb ρ' π y * f (y ∘ σ))]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 1
  · unfold drawProb
    rw [← Equiv.prod_comp σ]
    simp [h]
  · congr 1; ext p; simp

end ConflictGraph

end SevenRows
