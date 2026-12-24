module

public import SoftConflicts.Statement
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Three remarks on soft conflicts

* `total_eq_expected`: `total G u` is the expected number of independent transversals if every
  edge is kept with probability `u`.
* `jensen`, `average_le`: the bound by Jensen's inequality.
* `two_rows`: with two rows and full loads all systems have the same mean.
-/

namespace SoftConflicts

open Finset
open scoped Classical

variable {n d : ℕ}

/-! ### Random edges -/

/-- The edges between the labels of the choice `x`. -/
noncomputable def chosenEdges (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) :
    Finset (Sym2 (Fin n × Fin (2 * d))) :=
  Finset.image (fun p ↦ s((p.1, x p.1), (p.2, x p.2)))
    {p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (p.1, x p.1) (p.2, x p.2)}

theorem card_chosenEdges (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) :
    #(chosenEdges G x) = conflicts G x := by
  refine card_image_of_injOn fun p hp q hq h ↦ ?_
  have hp1 : p.1 < p.2 := by simpa using (mem_filter.mp hp).2.1
  have hq1 : q.1 < q.2 := by simpa using (mem_filter.mp hq).2.1
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1
  · have e1 : p.1 = q.2 := (Prod.mk.inj h1).1
    have e2 : p.2 = q.1 := (Prod.mk.inj h2).1
    rw [e1, e2] at hp1
    exact absurd hp1 hq1.asymm

theorem conflicts_eq_zero_iff (G : SimpleGraph (Fin n × Fin (2 * d)))
    {A : Finset (Sym2 (Fin n × Fin (2 * d)))} (hA : A ⊆ G.edgeFinset) (x : Fin n → Fin (2 * d)) :
    conflicts (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n × Fin (2 * d))))) x = 0 ↔
      Disjoint A (chosenEdges G x) := by
  unfold conflicts chosenEdges
  simp only [card_eq_zero, filter_eq_empty_iff, disjoint_right]
  constructor
  · intro h e he heA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have hp' := (mem_filter.mp hp).2
    exact h (mem_univ p) ⟨hp'.1, (SimpleGraph.fromEdgeSet_adj _).mpr ⟨heA, hp'.2.ne⟩⟩
  · intro h p _ hp
    have hpA : s((p.1, x p.1), (p.2, x p.2)) ∈ A := ((SimpleGraph.fromEdgeSet_adj _).mp hp.2).1
    exact h (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ p, hp.1, SimpleGraph.mem_edgeFinset.mp (hA hpA)⟩)) hpA

/-- A random subset of `E` misses `F` with probability `(1 - u) ^ #F`. -/
theorem sum_disjoint {α : Type*} [DecidableEq α] {E F : Finset α} (hF : F ⊆ E) (u : ℝ) :
    ∑ A ∈ E.powerset with Disjoint A F, u ^ #A * (1 - u) ^ (#E - #A) = (1 - u) ^ #F := by
  have h : {A ∈ E.powerset | Disjoint A F} = (E \ F).powerset := by
    ext A
    simp only [mem_filter, mem_powerset, subset_sdiff]
  rw [h]
  have h1 := sum_pow_mul_eq_add_pow u (1 - u) (E \ F)
  rw [add_sub_cancel, one_pow] at h1
  rw [show (1 - u) ^ #F = (1 - u) ^ #F *
    ∑ A ∈ (E \ F).powerset, u ^ #A * (1 - u) ^ (#(E \ F) - #A) by rw [h1, mul_one], mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  have h2 := card_le_card (mem_powerset.mp hA)
  have h3 := card_sdiff_add_card_eq_card hF
  rw [show #E - #A = #F + (#(E \ F) - #A) by omega, pow_add]
  ring

theorem total_eq_expected (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) :
    total G u = ∑ A ∈ G.edgeFinset.powerset, u ^ #A * (1 - u) ^ (#G.edgeFinset - #A) *
      #{x : Fin n → Fin (2 * d) |
        conflicts (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n × Fin (2 * d))))) x = 0} := by
  have h (x : Fin n → Fin (2 * d)) : chosenEdges G x ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hp).2.2
  have h' (x : Fin n → Fin (2 * d)) : (1 - u) ^ conflicts G x = ∑ A ∈ G.edgeFinset.powerset,
      if Disjoint A (chosenEdges G x) then u ^ #A * (1 - u) ^ (#G.edgeFinset - #A) else 0 := by
    rw [← card_chosenEdges, ← sum_disjoint (h x) u, sum_filter]
  unfold total
  rw [sum_congr rfl fun x _ ↦ h' x, sum_comm]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Disjoint A (chosenEdges G x)
  · simp [hx, (conflicts_eq_zero_iff G (mem_powerset.mp hA) x).mpr hx]
  · simp [hx, mt (conflicts_eq_zero_iff G (mem_powerset.mp hA) x).mp hx]

/-! ### Jensen's inequality -/

/-- The mean number of conflicts. -/
noncomputable def average (G : SimpleGraph (Fin n × Fin (2 * d))) : ℝ :=
  (∑ x : Fin n → Fin (2 * d), (conflicts G x : ℝ)) / (2 * d) ^ n

theorem jensen (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d))) {u : ℝ} (hu : u < 1) :
    (2 * d) ^ n * (1 - u) ^ average G ≤ total G u := by
  have ht : 0 < 1 - u := by linarith
  have hN : (0 : ℝ) < (2 * d) ^ n := by positivity
  have hsum : ∑ x : Fin n → Fin (2 * d), (conflicts G x : ℝ) = average G * (2 * d) ^ n :=
    (div_mul_cancel₀ _ hN.ne').symm
  have hcard : ∑ _x : Fin n → Fin (2 * d), (1 : ℝ) = (2 * d) ^ n := by simp
  have h (x : Fin n → Fin (2 * d)) :
      (1 - u) ^ average G * (1 + (conflicts G x - average G) * Real.log (1 - u)) ≤
        (1 - u) ^ conflicts G x := by
    have h1 : (1 - u) ^ conflicts G x =
        (1 - u) ^ average G * Real.exp ((conflicts G x - average G) * Real.log (1 - u)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
    linarith [Real.add_one_le_exp ((conflicts G x - average G) * Real.log (1 - u))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ ↦ h x)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib, hsum, hcard, sum_const, card_univ]
  simp
  ring

/-- Choosing the label of the row `j` once more does not change a sum over all choices. -/
theorem sum_update (j : Fin n) (f : (Fin n → Fin (2 * d)) → ℝ) :
    ∑ x, ∑ b, f (Function.update x j b) = 2 * d * ∑ x, f x := by
  let e : (Fin n → Fin (2 * d)) × Fin (2 * d) → (Fin n → Fin (2 * d)) × Fin (2 * d) :=
    fun p ↦ (Function.update p.1 j p.2, p.1 j)
  have he : Function.Involutive e := fun p ↦ by simp [e]
  have h := Equiv.sum_comp he.toPerm fun p ↦ f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa [e, ← mul_sum] using h

theorem sum_row_le {G : SimpleGraph (Fin n × Fin (2 * d))}
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (i : Fin n) :
    2 * d * ∑ x : Fin n → Fin (2 * d), ∑ j,
      (if j ≠ i ∧ G.Adj (i, x i) (j, x j) then (1 : ℝ) else 0) ≤
      (2 * d) ^ n * d := by
  rw [sum_comm, mul_sum]
  have h (j : Fin n) : 2 * (d : ℝ) *
      ∑ x : Fin n → Fin (2 * d), (if j ≠ i ∧ G.Adj (i, x i) (j, x j) then (1 : ℝ) else 0) =
      ∑ x : Fin n → Fin (2 * d), ∑ b, if j ≠ i ∧ G.Adj (i, x i) (j, b) then (1 : ℝ) else 0 := by
    rw [← sum_update j]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne (Ne.symm hj)]
  rw [sum_congr rfl fun j _ ↦ h j, sum_comm]
  have hx (x : Fin n → Fin (2 * d)) :
      ∑ j, ∑ b, (if j ≠ i ∧ G.Adj (i, x i) (j, b) then (1 : ℝ) else 0) ≤ d := by
    rw [← Fintype.sum_prod_type' fun j b ↦ if j ≠ i ∧ G.Adj (i, x i) (j, b) then (1 : ℝ) else 0]
    rw [sum_boole]
    have h1 := hG (i, x i)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h1
    exact_mod_cast h1
  refine (sum_le_sum fun x _ ↦ hx x).trans (le_of_eq ?_)
  simp

theorem average_le (hd : 1 ≤ d) {G : SimpleGraph (Fin n × Fin (2 * d))}
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) : average G ≤ n / 4 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  let f (x : Fin n → Fin (2 * d)) (i j : Fin n) : ℝ :=
    if j ≠ i ∧ G.Adj (i, x i) (j, x j) then 1 else 0
  have hf (x : Fin n → Fin (2 * d)) : 2 * (conflicts G x : ℝ) = ∑ i, ∑ j, f x i j := by
    have h1 : (conflicts G x : ℝ) = ∑ i, ∑ j, if i < j then f x i j else 0 := by
      unfold conflicts
      rw [card_filter, Fintype.sum_prod_type]
      push_cast
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp [f, hij, hij.ne']
      · simp [hij]
    have h2 : (conflicts G x : ℝ) = ∑ i, ∑ j, if j < i then f x i j else 0 := by
      rw [h1, sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      simp only [f, ne_comm, G.adj_comm]
    rw [two_mul]
    nth_rw 1 [h1]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.asymm]
    · simp [f]
    · simp [h, h.asymm]
  have h := sum_le_sum fun i (_ : i ∈ univ) ↦ sum_row_le hG i
  rw [← mul_sum, sum_comm, ← sum_congr rfl fun x _ ↦ hf x, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  unfold average
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Two rows -/

theorem two_rows (hd : 1 ≤ d) (c : Fin (2 * d) → Fin (2 * d) → ℝ)
    (hc : ∀ a, (∑ b, c a b) / (2 * d) = 1 / 2) (u : ℝ) :
    (∑ a, ∑ b, (1 - u * c a b)) / (2 * d) ^ 2 = 1 - u / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h (a : Fin (2 * d)) : ∑ b, c a b = d := by
    have := hc a
    field_simp at this
    linarith
  simp only [sum_sub_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end SoftConflicts
