module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import NestedHalves.RemoveRow

/-!
# Graphs and masses as conflict probabilities

A graph on the labels, `2 * d` in every row, gives conflict probabilities `graphConflict G` and the
weight `1 / (2 * d)` for every label (`fractional_graph`). The transversals through a given label
are counted by a mean (`mean_graph`).
-/

@[expose] public noncomputable section
open Finset NestedHalves
open Transversals (pairProduct pairProduct_insert)
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- Independent transversals: one label in every row, without conflicts. -/
def transversals (G : SimpleGraph (Σ r, L r)) : Finset (∀ r, L r) :=
  {x | ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- Probability `1` for the edges between different rows. -/
def graphConflict (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : ℝ :=
  if v.1 ≠ u.1 ∧ G.Adj u v then 1 else 0

variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

omit [Fintype R] in
theorem sum_weight (hd : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d) (r : R) :
    ∑ _a : L r, 1 / (2 * d : ℝ) = 1 := by
  rw [sum_const, card_univ, rows, nsmul_eq_mul]
  push_cast
  field_simp

theorem fractional_graph (hd : 0 < d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    Fractional (fun _ => 1 / (2 * d : ℝ)) (graphConflict G) where
  symm u v := if_congr (by rw [ne_comm, SimpleGraph.adj_comm]) rfl rfl
  nonneg u v := by unfold graphConflict; split_ifs <;> norm_num
  le_one u v := by unfold graphConflict; split_ifs <;> norm_num
  row u v h := ite_eq_right fun h' => h'.1 h.symm
  degree u := by
    have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h : (#{v | v.1 ≠ u.1 ∧ G.Adj u v} : ℝ) ≤ d := by exact_mod_cast degree u
    unfold graphConflict
    rw [← mul_sum, sum_boole, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem graphConflict_le {i : R} {a b : L i}
    (h : {u | u.1 ≠ i ∧ G.Adj ⟨i, a⟩ u} ⊆ {u | u.1 ≠ i ∧ G.Adj ⟨i, b⟩ u}) (v : Σ r, L r) :
    graphConflict G ⟨i, a⟩ v ≤ graphConflict G ⟨i, b⟩ v := by
  unfold graphConflict
  by_cases h2 : v.1 ≠ i ∧ G.Adj ⟨i, a⟩ v
  · rw [ite_eq_left h2, ite_eq_left (show v.1 ≠ i ∧ G.Adj ⟨i, b⟩ v from h h2)]
  · rw [ite_eq_right h2]
    split_ifs <;> norm_num

variable [LinearOrder R]

theorem free_graph (x : ∀ r, L r) :
    free (graphConflict G) univ x = if x ∈ transversals G then 1 else 0 := by
  simp only [transversals, mem_filter, mem_univ, true_and]
  unfold free pairProduct
  split_ifs with h
  · refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
    unfold graphConflict
    dsimp only
    rw [ite_eq_right fun h' => h i j h'.1.symm h'.2, sub_zero]
  · push Not at h
    obtain ⟨i, j, hij, h⟩ := h
    have : ∃ i j, i < j ∧ G.Adj ⟨i, x i⟩ ⟨j, x j⟩ := by
      rcases lt_or_gt_of_ne hij with h2 | h2
      exacts [⟨i, j, h2, h⟩, ⟨j, i, h2, h.symm⟩]
    obtain ⟨i, j, hij, h⟩ := this
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hij⟩) ?_)
    unfold graphConflict
    dsimp only
    rw [ite_eq_left ⟨hij.ne', h⟩, sub_self]

/-- Transversals with a property `P`. -/
theorem mean_graph (P : (∀ r, L r) → Prop) :
    mean (fun _ => 1 / (2 * d : ℝ))
        (fun x => (if P x then 1 else 0) * free (graphConflict G) univ x) =
      #{x ∈ transversals G | P x} / (2 * d) ^ Fintype.card R := by
  unfold mean
  simp only [prod_const, card_univ, free_graph, ← mul_sum, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div, inv_pow,
    inv_mul_eq_div]
  congr 3
  ext x
  simp [and_comm]

theorem mean_free_graph : mean (fun _ => 1 / (2 * d : ℝ)) (free (graphConflict G) univ) =
    #(transversals G) / (2 * d) ^ Fintype.card R := by
  have h := mean_graph (G := G) (d := d) fun _ => True
  simpa using h

/-! ### Masses -/

/-- The number of choices, weighted by the masses `m` and the strengths `t`. -/
def total (m : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) : ℝ :=
  ∑ x : ∀ r, L r, (∏ i, m ⟨i, x i⟩) *
    ∏ i, ∏ j with i < j, (1 - t ⟨i, x i⟩ ⟨j, x j⟩)

theorem total_eq (m : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) :
    total m t = 2 ^ Fintype.card R * mean (fun v => m v / 2) (free t univ) := by
  rw [total, mean, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_div_distrib, prod_const, card_univ, free, pairProduct]
  field_simp

end UnusedClasses
