module

public import ThreeRows.Statement
public import Mathlib.Tactic

@[expose] public section

/-!
# The conflicts between two rows

`link G μ i j` is the weight of the conflicts between the rows `i` and `j`. The conflicts at one row
and the weight of all conflicts are sums of these numbers.
-/

namespace ThreeRows

open Finset
open scoped Classical

universe u

variable {n : ℕ} {V : Fin n → Type u} [∀ i, Fintype (V i)]
  (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ)

/-- The total weight of the conflicts between the rows `i` and `j`. -/
noncomputable def link (i j : Fin n) : ℝ :=
  if i = j then 0 else ∑ v, ∑ w, if G.Adj ⟨i, v⟩ ⟨j, w⟩ then μ ⟨i, v⟩ * μ ⟨j, w⟩ else 0

@[simp] lemma link_self (i : Fin n) : link G μ i i = 0 := ite_eq_left rfl

lemma link_comm (i j : Fin n) : link G μ i j = link G μ j i := by
  unfold link
  rw [sum_comm]
  simp only [eq_comm (a := i), G.adj_comm ⟨i, _⟩, mul_comm (μ ⟨i, _⟩)]

lemma degree_eq (i : Fin n) (v : V i) :
    degree G μ ⟨i, v⟩ =
      ∑ j, if j = i then 0 else ∑ w, if G.Adj ⟨i, v⟩ ⟨j, w⟩ then μ ⟨j, w⟩ else 0 := by
  rw [degree, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h]

lemma rowConflict_eq (i : Fin n) : rowConflict G μ i = ∑ j, link G μ i j := by
  simp only [rowConflict, degree_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · simp [link, h, Ne.symm h, mul_sum]

lemma conflictWeight_eq :
    conflictWeight G μ = ∑ i, ∑ j, if i < j then link G μ i j else 0 := by
  rw [conflictWeight, sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_sigma]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [link, h, h.ne]
  · simp [h]

lemma two_mul_conflictWeight : 2 * conflictWeight G μ = ∑ i, ∑ j, link G μ i j := by
  have swap : conflictWeight G μ = ∑ i, ∑ j, if j < i then link G μ i j else 0 := by
    rw [conflictWeight_eq, sum_comm]
    simp only [link_comm G μ]
  rw [two_mul]
  nth_rw 1 [conflictWeight_eq]
  rw [swap, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]

/-- `∑ c_i = 2 n - A - 2 e`. -/
lemma sum_unused : ∑ i, unused G μ i = 2 * n - totalDeficit μ - 2 * conflictWeight G μ := by
  simp only [two_mul_conflictWeight, unused, rowConflict_eq, totalDeficit, deficit,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma surplusCondition : SurplusCondition.{u} := by
  intro n V _ G μ
  rw [sum_unused]
  constructor <;> intro h <;> linarith

variable {G μ}

lemma Admissible.unused_nonneg (h : Admissible G μ) (i : Fin n) : 0 ≤ unused G μ i := by
  rw [unused, rowWeight, rowConflict, ← sum_sub_distrib]
  refine sum_nonneg fun v _ => ?_
  rcases (h.nonneg ⟨i, v⟩).eq_or_lt with h0 | h0
  · simp [← h0]
  · nlinarith [h.degree_le _ h0]

end ThreeRows
