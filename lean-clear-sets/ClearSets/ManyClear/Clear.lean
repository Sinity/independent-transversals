module

public import ClearSets.ManyClear.Mean
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clear rows

`clear G R x` is the set of the rows in `R` whose label has no conflict with the label of another
row in `R`. `num G R j x` is the number of its subsets with `j` elements, and `moment μ G R j` is
the mean of this number. `hits G R M j x` counts the subsets with a label in `M`.

* `clear_erase`: the clear rows after a row is left out.
* `hits_le`: the number of hits.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The rows without conflicts. -/
noncomputable def clear (G : SimpleGraph (I × V)) (R : Finset I) (x : I → V) : Finset I :=
  {i ∈ R | ∀ k ∈ R, ¬ G.Adj (i, x i) (k, x k)}

/-- The clear rows whose label is not in `M`. -/
noncomputable def clearOff (G : SimpleGraph (I × V)) (R : Finset I) (M : Set (I × V)) (x : I → V) :
    Finset I :=
  {i ∈ clear G R x | (i, x i) ∉ M}

/-- The number of sets of `j` clear rows. -/
noncomputable def num (G : SimpleGraph (I × V)) (R : Finset I) (j : ℕ) (x : I → V) : ℝ :=
  (#(clear G R x)).choose j

/-- The number of sets of `j` clear rows with a label in `M`. -/
noncomputable def hits (G : SimpleGraph (I × V)) (R : Finset I) (M : Set (I × V)) (j : ℕ)
    (x : I → V) : ℝ :=
  num G R j x - (#(clearOff G R M x)).choose j

/-- The mean number of sets of `j` clear rows. -/
noncomputable def moment (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (R : Finset I) (j : ℕ) : ℝ :=
  mean μ (num G R j)

/-- The labels in conflict with a label. -/
def nbr (G : SimpleGraph (I × V)) (p : I × V) : Set (I × V) := {q | G.Adj p q}

variable {G : SimpleGraph (I × V)} {R : Finset I} {M : Set (I × V)} {j : ℕ} {x : I → V}

omit [Fintype V] in
lemma mem_clear {i : I} : i ∈ clear G R x ↔ i ∈ R ∧ ∀ k ∈ R, ¬ G.Adj (i, x i) (k, x k) := by
  simp [clear]

omit [Fintype V] in
lemma mem_clearOff {i : I} : i ∈ clearOff G R M x ↔ i ∈ clear G R x ∧ (i, x i) ∉ M := mem_filter

omit [Fintype V] in
lemma num_nonneg : 0 ≤ num G R j x := Nat.cast_nonneg _

omit [Fintype V] in
/-- The clear rows after the row `l` is left out. -/
lemma clear_erase {l : I} (hl : l ∈ R) :
    (clear G R x).erase l = clearOff G (R.erase l) (nbr G (l, x l)) x := by
  ext i
  simp only [mem_erase, mem_clearOff, mem_clear, nbr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, h2⟩, fun k hk ↦ h3 k hk.2⟩, fun h ↦ h3 l hl h.symm⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun k hk h ↦ ?_⟩
    by_cases hkl : k = l
    · subst hkl
      exact h4 h.symm
    · exact h3 k ⟨hkl, hk⟩ h

omit [Fintype V] in
/-- The upper bound for the clear rows when a row is left out. -/
lemma num_le {l : I} (hl : l ∈ R) :
    num G R (j + 1) x ≤ num G (R.erase l) (j + 1) x + num G (R.erase l) j x := by
  have h1 : #(clear G R x) ≤ #(clear G (R.erase l) x) + 1 := by
    have h2 := card_le_card (filter_subset (fun i ↦ (i, x i) ∉ nbr G (l, x l))
      (clear G (R.erase l) x))
    have h3 := congrArg card (clear_erase (G := G) (x := x) hl)
    rw [clearOff] at h3
    have := pred_card_le_card_erase (s := clear G R x) (a := l)
    omega
  have h2 := Nat.choose_le_choose (j + 1) h1
  rw [Nat.choose_succ_succ'] at h2
  rw [num, num, num]
  exact_mod_cast h2.trans (Nat.add_comm _ _).le

omit [Fintype V] in
/-- The lower bound for the clear rows when a row is left out. -/
lemma le_num {l : I} (hl : l ∈ R) :
    num G (R.erase l) j x - hits G (R.erase l) (nbr G (l, x l)) j x ≤ num G R j x := by
  rw [hits, sub_sub_cancel, ← clear_erase hl]
  exact Nat.cast_le.mpr (Nat.choose_le_choose j (card_erase_le))

lemma choose_sub_le (a h j : ℕ) :
    ((a + h).choose (j + 1) : ℝ) - a.choose (j + 1) ≤ h * (a + h - 1).choose j := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h1 : ((a + h - 1).choose j : ℝ) ≤ (a + h).choose j :=
      Nat.cast_le.mpr (Nat.choose_le_choose j (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) h)
    rw [← add_assoc, Nat.choose_succ_succ', Nat.add_sub_cancel]
    push_cast
    linarith

omit [Fintype V] in
/-- **The number of hits.** -/
lemma hits_le : hits G R M (j + 1) x ≤
    ∑ b ∈ R, (if (b, x b) ∈ M then 1 else 0) * num G (R.erase b) j x := by
  have h1 := card_filter_add_card_filter_not (s := clear G R x) fun i ↦ (i, x i) ∈ M
  set c := #(clear G R x) with hc
  have h2 : hits G R M (j + 1) x ≤ #{i ∈ clear G R x | (i, x i) ∈ M} * (c - 1).choose j := by
    have := choose_sub_le #(clearOff G R M x) #{i ∈ clear G R x | (i, x i) ∈ M} j
    rw [clearOff, add_comm, h1] at this
    exact this
  refine h2.trans ?_
  have h3 : (#{i ∈ clear G R x | (i, x i) ∈ M} * (c - 1).choose j : ℝ) =
      ∑ b ∈ clear G R x with (b, x b) ∈ M, ((c - 1).choose j : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
  rw [h3, sum_filter]
  refine (sum_le_sum fun b hb ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
    (s := clear G R x) (filter_subset _ _) fun b _ _ ↦ mul_nonneg (by split_ifs <;> simp)
      num_nonneg)
  split_ifs with hM
  · rw [one_mul]
    refine Nat.cast_le.mpr (Nat.choose_le_choose j ?_)
    rw [hc, ← card_erase_of_mem hb, clear_erase (mem_clear.mp hb).1]
    exact card_le_card (filter_subset _ _)
  · simp

omit [Fintype V] in
/-- The number of clear rows depends only on the labels of these rows. -/
lemma dependsOn_num : DependsOn (num G R j) (R : Set I) := fun x y h ↦ by
  have : clear G R x = clear G R y := filter_congr fun i hi ↦ forall₂_congr fun k hk ↦ by
    rw [h i (mem_coe.mpr hi), h k (mem_coe.mpr hk)]
  rw [num, num, this]

end ClearSets
