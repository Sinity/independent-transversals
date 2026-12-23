module

public import SoftConflicts

@[expose] public section

/-!
# The ring bound for soft conflicts

There are `n` rows of `2 * d` labels, and one label is chosen from every row. The definitions below
use Mathlib only.

* `ring_bound`: labels are in conflict if they are adjacent in a graph, and a choice has the weight
  `(1 - u) ^ (number of conflicts)`.
* `log_bound`: a stronger inequality, for conflicts with values in `[0, 1]`.
-/

namespace SoftConflictsCheck

open Finset
open scoped Classical

variable {n d : ℕ}

/-! ### Graphs -/

/-- The number of conflicts in the choice `x`, one for each pair of rows whose labels conflict. -/
noncomputable def conflicts (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (p.1, x p.1) (p.2, x p.2)}

/-- The sum of `(1 - u) ^ (number of conflicts)` over all choices of one label from each row. -/
noncomputable def total (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) : ℝ :=
  ∑ x : Fin n → Fin (2 * d), (1 - u) ^ conflicts G x

/-- A ring: `σ` arranges the rows in one cycle, and `p` splits every row into two halves of `d`
labels. The first half of every row is joined completely to the second half of the next row, and
there are no other edges between different rows. -/
def IsRing (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → (Fin (2 * d) ≃ Bool × Fin d)),
    (∀ i j, ∃ k : ℕ, σ^[k] i = j) ∧
    ∀ i j a b, i ≠ j ∧ G.Adj (i, a) (j, b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- **The ring bound for soft conflicts.** Let `n ≥ 3`, let every label have at most `d` neighbours
in other rows, and let `0 ≤ u ≤ 1 / 220` and `s = √(1 - u)`. Then the sum of
`(1 - u) ^ (number of conflicts)` over all choices is at least `d ^ n * ((1 + s) ^ n + (1 - s) ^ n)`.
For `u > 0` equality holds exactly for the rings. -/
theorem ring_bound (G : SimpleGraph (Fin n × Fin (2 * d))) (hn : 3 ≤ n) (hd : 1 ≤ d)
    (degree : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 220) :
    d ^ n * ((1 + √(1 - u)) ^ n + (1 - √(1 - u)) ^ n) ≤ total G u ∧
      (0 < u → (total G u = d ^ n * ((1 + √(1 - u)) ^ n + (1 - √(1 - u)) ^ n) ↔ IsRing G)) :=
  SoftConflicts.ringBound n d G hn hd degree u h0 h1

/-! ### Conflicts with values in `[0, 1]`

`c i j a b` is the conflict of the label `a` of the row `i` with the label `b` of the row `j`. The
values for `i = j` play no role. -/

/-- The load of the label `a` of the row `i` from the row `j`. -/
noncomputable def load (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (i j : Fin n)
    (a : Fin (2 * d)) : ℝ := (∑ b, c i j a b) / (2 * d)

/-- The mean of `∏ (1 - u * c)` over all choices, with one factor for each pair of rows. -/
noncomputable def mean (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (u : ℝ) : ℝ :=
  (∑ x : Fin n → Fin (2 * d), ∏ p : Fin n × Fin n with p.1 < p.2,
    (1 - u * c p.1 p.2 (x p.1) (x p.2))) / (2 * d) ^ n

/-- The expected number of conflicts. -/
noncomputable def mass (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) : ℝ :=
  ∑ p : Fin n × Fin n with p.1 < p.2, (∑ a, ∑ b, c p.1 p.2 a b) / (2 * d) ^ 2

/-- The defect of a pair of rows. It is `0` for a complete link between two halves. -/
noncomputable def defect (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (i j : Fin n) : ℝ :=
  (∑ a, ∑ b, (c i j a b * (2 * (1 / 2 - load c i j a) * (1 / 2 - load c j i b) + 1 / 4 -
    load c i j a * load c j i b) + (1 - c i j a b) * (load c i j a * load c j i b))) / (2 * d) ^ 2

/-- **The ring bound with its gain**, for `0 ≤ u ≤ 1 / 100`. Missing conflicts increase the mean,
and for `u ≤ 1 / 220` so do the defects. The mean for the ring is
`((1 + s) / 2) ^ n + ((1 - s) / 2) ^ n` with `s = √(1 - u)`. -/
theorem log_bound (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (hn : 3 ≤ n) (hd : 1 ≤ d)
    (symm : ∀ i j a b, c i j a b = c j i b a) (nonneg : ∀ i j a b, 0 ≤ c i j a b)
    (le_one : ∀ i j a b, c i j a b ≤ 1) (loads : ∀ i a, ∑ j ∈ univ.erase i, load c i j a ≤ 1 / 2)
    (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    Real.log (((1 + √(1 - u)) / 2) ^ n + ((1 - √(1 - u)) / 2) ^ n) + u * (n / 4 - mass c) +
        u ^ 2 / 2 * (1 - 220 * u) * (∑ p : Fin n × Fin n with p.1 < p.2, defect c p.1 p.2) ≤
      Real.log (mean c u) ∧ ∀ i j, i ≠ j → 0 ≤ defect c i j := by
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  let Q : SoftConflicts.Sys (Fin n) (Fin (2 * d)) :=
    { c := fun i j a b => if i = j then 0 else c i j a b
      symm := fun i j a b => by simp only [eq_comm, symm i j]
      diag := fun i a b => by simp
      nonneg := fun i j a b => by split_ifs; exacts [le_rfl, nonneg i j a b]
      le_one := fun i j a b => by split_ifs; exacts [zero_le_one, le_one i j a b]
      load_le := fun i a => by
        refine le_of_eq_of_le ?_ (loads i a)
        rw [← add_sum_erase _ _ (mem_univ i)]
        simp only [ite_true, expect_const_zero, zero_add]
        refine sum_congr rfl fun j hj => ?_
        simp [load, (ne_of_mem_erase hj).symm, Fintype.expect_eq_sum_div_card] }
  have hQ : ∀ {i j}, i ≠ j → Q.c i j = c i j := fun h => by ext a b; exact ite_eq_right h
  have hpart : ∀ {i j}, i ≠ j → SoftConflicts.part Q.c i j = load c i j := fun h => by
    ext a
    simp [SoftConflicts.part, load, hQ h, Fintype.expect_eq_sum_div_card]
  have hmean : SoftConflicts.mean Q.c u univ = mean c u := by
    simp only [SoftConflicts.mean, SoftConflicts.weight, mean, univ_product_univ,
      Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => prod_congr rfl fun p hp => ?_
    rw [hQ (mem_filter.mp hp).2.ne]
  have hdefect : ∀ {i j}, i ≠ j → SoftConflicts.defect Q.c i j = defect c i j := fun h => by
    simp only [SoftConflicts.defect, hpart h, hpart h.symm, hQ h, defect,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
    push_cast
    rw [div_div, ← sq]
  have hdiag : ∀ i a, SoftConflicts.part Q.c i i a = 0 := fun i a => by
    simp [SoftConflicts.part, Q.diag]
  have key := SoftConflicts.log_bound (d := d) (Fintype.card_fin _) (by rwa [Fintype.card_fin]) Q
    h0 h1
  rw [SoftConflicts.sum_sum_eq _ (SoftConflicts.dens_symm Q.symm) fun i => by
      simp [SoftConflicts.dens, hdiag],
    SoftConflicts.sum_sum_eq _ (fun i j => by
      rw [SoftConflicts.defect_eq Q.symm, SoftConflicts.defect_eq Q.symm j i,
        SoftConflicts.dens_symm Q.symm i j]; ring) fun i => by
      simp [SoftConflicts.defect, hdiag, Q.diag],
    mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, hmean,
    univ_product_univ, Fintype.card_fin,
    sum_congr rfl fun p hp => hdefect (mem_filter.mp hp).2.ne] at key
  have hmass : ∑ p : Fin n × Fin n with p.1 < p.2, SoftConflicts.dens Q.c p.1 p.2 = mass c := by
    refine sum_congr rfl fun p hp => ?_
    simp only [SoftConflicts.dens, hpart (mem_filter.mp hp).2.ne, load,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
    push_cast
    rw [div_div, ← sq]
  rw [hmass] at key
  exact ⟨key, fun i j h => hdefect h ▸ SoftConflicts.defect_nonneg Q i j⟩

end SoftConflictsCheck

#print axioms SoftConflictsCheck.ring_bound
#print axioms SoftConflictsCheck.log_bound
