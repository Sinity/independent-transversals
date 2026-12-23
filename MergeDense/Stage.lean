module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merging rows

`E a b` says that the original labels `a` and `b` are in conflict. A label of a merged row is the
union of a label of each of the two rows, so all labels are sets of original labels. Two sets are in
conflict if some of their elements are.

A `Stage` has a set of current rows, the masses of their labels, and for every row the sum of the
losses and of the gains in density (in powers of two) of the merges that led to it. `MergesWith` is
one merge along a coupling `τ`. `Stage.Valid` collects what a merge keeps. The last condition,
`budget`, says that a merge pays for its costs by the conflicts that disappear.
-/

@[expose] public section

namespace MergeDense.Internal

open Finset
open scoped Classical

variable {R X : Type*} [Fintype X]

/-- Two sets of labels are in conflict if some label of one is in conflict with some label of the
other. -/
def Conflict (E : X → X → Prop) (v w : Set X) : Prop := ∃ a ∈ v, ∃ b ∈ w, E a b

/-- The mass of the neighbours of `v` in the row `s`. -/
noncomputable def nbr (E : X → X → Prop) (m : R → Set X → ℝ) (v : Set X) (s : R) : ℝ :=
  ∑ w, if Conflict E v w then m s w else 0

/-- The current rows with the masses of their labels, and the costs of the merges so far. -/
structure Stage (R X : Type*) where
  /-- The current rows. -/
  rows : Finset R
  /-- The masses of the labels. -/
  mass : R → Set X → ℝ
  /-- The sum of the losses in the merges that led to a row. -/
  loss : R → ℝ
  /-- The sum of the logarithms to base `2` of the densities in these merges. -/
  gain : R → ℝ

/-- The row `Q` is merged into `M` along the coupling `τ`, with loss at most `φ` and density at most
`2 ^ g`. -/
def MergesWith (E : X → X → Prop) (M Q : R) (φ g : ℝ) (S S' : Stage R X) : Prop :=
  0 ≤ φ ∧ 0 ≤ g ∧ φ + g ≤ (∑ v, S.mass M v * nbr E S.mass v Q) - 1 ∧
  ∃ τ : Set X → Set X → ℝ, (∀ v w, 0 ≤ τ v w) ∧
    (∀ v, ∑ w, τ v w = S.mass M v) ∧ (∀ w, ∑ v, τ v w = S.mass Q w) ∧
    (∀ v w, τ v w ≠ 0 → ∑ s ∈ (S.rows.erase Q).erase M, nbr E S.mass (v ∪ w) s ≤ 1) ∧
    ∑ v, ∑ w, max 0 (τ v w -
      if Conflict E v w then 0 else 2 ^ g * (S.mass M v * S.mass Q w)) ≤ φ ∧
    S'.rows = S.rows.erase Q ∧
    S'.mass = Function.update S.mass M (fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) ∧
    S'.loss = Function.update S.loss M (S.loss M + S.loss Q + φ) ∧
    S'.gain = Function.update S.gain M (S.gain M + S.gain Q + g)

/-- One merge of two rows other than `r₀`. -/
def Merges (E : X → X → Prop) (r₀ : R) (S S' : Stage R X) : Prop :=
  ∃ M ∈ S.rows, ∃ Q ∈ S.rows, M ≠ Q ∧ M ≠ r₀ ∧ Q ≠ r₀ ∧ ∃ φ g, MergesWith E M Q φ g S S'

/-- The properties that a merge keeps. -/
structure Stage.Valid (E : X → X → Prop) (r₀ : R) (S : Stage R X) : Prop where
  mem_rows : r₀ ∈ S.rows
  mass_nonneg : ∀ r v, 0 ≤ S.mass r v
  mass_sum : ∀ r, ∑ v, S.mass r v = 2
  degree : ∀ r ∈ S.rows, ∀ v, S.mass r v ≠ 0 → ∑ s ∈ S.rows.erase r, nbr E S.mass v s ≤ 1
  loss_nonneg : ∀ r, 0 ≤ S.loss r
  gain_nonneg : ∀ r, 0 ≤ S.gain r
  budget : ∀ r ∈ S.rows, r ≠ r₀ → ∑ v, S.mass r v * ∑ s ∈ S.rows.erase r, nbr E S.mass v s
    + 2 * S.loss r + 2 * S.gain r ≤ 2

variable {E : X → X → Prop}

omit [Fintype X] in
theorem conflict_comm (hE : ∀ a b, E a b → E b a) (v w : Set X) :
    Conflict E v w ↔ Conflict E w v :=
  ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, hE _ _ h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, hE _ _ h⟩⟩

omit [Fintype X] in
theorem conflict_union_left {v w z : Set X} :
    Conflict E (v ∪ w) z ↔ Conflict E v z ∨ Conflict E w z := by
  simp only [Conflict, Set.mem_union, or_and_right, exists_or]

omit [Fintype X] in
theorem conflict_union_right {v w z : Set X} :
    Conflict E z (v ∪ w) ↔ Conflict E z v ∨ Conflict E z w := by
  simp only [Conflict, Set.mem_union, or_and_right, exists_or, and_or_left]

/-- A sum over the labels of the merged row. -/
theorem sum_merged_mul (τ : Set X → Set X → ℝ) (f : Set X → ℝ) :
    ∑ z, (∑ v, ∑ w, if v ∪ w = z then τ v w else 0) * f z = ∑ v, ∑ w, τ v w * f (v ∪ w) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem nbr_nonneg {m : R → Set X → ℝ} (hm : ∀ r v, 0 ≤ m r v) (v : Set X) (s : R) :
    0 ≤ nbr E m v s :=
  sum_nonneg fun w _ ↦ by split_ifs <;> simp [hm]

theorem nbr_union_le {m : R → Set X → ℝ} (hm : ∀ r v, 0 ≤ m r v) (v w : Set X) (s : R) :
    nbr E m (v ∪ w) s ≤ nbr E m v s + nbr E m w s := by
  rw [nbr, nbr, nbr, ← sum_add_distrib]
  refine sum_le_sum fun z _ ↦ ?_
  rw [conflict_union_left]
  have := hm s z
  by_cases h1 : Conflict E v z <;> by_cases h2 : Conflict E w z <;> simp [h1, h2, this]

/-- The mass of the conflicts between two rows, from both sides. -/
theorem sum_mul_nbr_comm (hE : ∀ a b, E a b → E b a) (m : R → Set X → ℝ) (r s : R) :
    ∑ v, m r v * nbr E m v s = ∑ w, m s w * nbr E m w r := by
  simp only [nbr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [conflict_comm hE v w]
  split_ifs <;> ring

/-- A label outside the merged rows does not gain neighbours. -/
theorem nbr_update_le {m : R → Set X → ℝ} {M Q : R} {τ : Set X → Set X → ℝ}
    (hτ : ∀ v w, 0 ≤ τ v w) (hM : ∀ v, ∑ w, τ v w = m M v) (hQ : ∀ w, ∑ v, τ v w = m Q w)
    (u : Set X) :
    nbr E (Function.update m M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) u M
      ≤ nbr E m u M + nbr E m u Q := by
  have h1 : nbr E (Function.update m M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) u M =
      ∑ v, ∑ w, τ v w * if Conflict E u (v ∪ w) then 1 else 0 := by
    rw [← sum_merged_mul τ fun z ↦ if Conflict E u z then 1 else 0]
    simp only [nbr, Function.update_self, mul_ite, mul_one, mul_zero]
  have h2 : nbr E m u M = ∑ v, ∑ w, τ v w * if Conflict E u v then 1 else 0 := by
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← sum_mul, hM, mul_ite, mul_one, mul_zero]
  have h3 : nbr E m u Q = ∑ v, ∑ w, τ v w * if Conflict E u w then 1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [← sum_mul, hQ, mul_ite, mul_one, mul_zero]
  rw [h1, h2, h3, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  rw [conflict_union_right, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hτ v w)
  by_cases h1 : Conflict E u v <;> by_cases h2 : Conflict E u w <;> simp [h1, h2]

theorem nbr_update_of_ne {m : R → Set X → ℝ} {M s : R} (hs : s ≠ M) (f : Set X → ℝ) (v : Set X) :
    nbr E (Function.update m M f) v s = nbr E m v s := by
  rw [nbr, Function.update_of_ne hs, nbr]

/-- **A merge keeps the properties.** -/
theorem Stage.Valid.merge (hE : ∀ a b, E a b → E b a) {r₀ : R} {S S' : Stage R X}
    (h : S.Valid E r₀) (hS : Merges E r₀ S S') : S'.Valid E r₀ := by
  obtain ⟨M, hM, Q, hQ, hMQ, hMr, hQr, φ, g, hφ, hg, hcost, τ, hτ, hτM, hτQ, hdeg, -, hrows, hmass,
    hloss, hgain⟩ := hS
  obtain ⟨rows', mass', loss', gain'⟩ := S'
  dsimp only at hrows hmass hloss hgain
  subst hrows hmass hloss hgain
  have hMe : M ∈ S.rows.erase Q := mem_erase.mpr ⟨hMQ, hM⟩
  have hQe : Q ∈ S.rows.erase M := mem_erase.mpr ⟨hMQ.symm, hQ⟩
  -- The labels of a row that is not merged.
  have hother : ∀ r ∈ S.rows, r ≠ M → r ≠ Q → ∀ u, ∑ s ∈ (S.rows.erase Q).erase r,
      nbr E (Function.update S.mass M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) u s
        ≤ ∑ s ∈ S.rows.erase r, nbr E S.mass u s := by
    intro r _ hrM hrQ u
    have h1 : M ∈ (S.rows.erase r).erase Q :=
      mem_erase.mpr ⟨hMQ, mem_erase.mpr ⟨hrM.symm, hM⟩⟩
    have h2 : Q ∈ S.rows.erase r := mem_erase.mpr ⟨hrQ.symm, hQ⟩
    rw [← add_sum_erase _ _ h2, erase_right_comm (a := Q) (b := r), ← add_sum_erase _ _ h1,
      ← add_sum_erase _ (nbr E S.mass u) h1, ← add_assoc]
    refine add_le_add ((nbr_update_le hτ hτM hτQ u).trans_eq (add_comm _ _)) (le_of_eq ?_)
    exact sum_congr rfl fun s hs ↦ nbr_update_of_ne (ne_of_mem_erase hs) _ _
  -- The labels of the merged row.
  have hmerged : ∀ u, ∑ s ∈ (S.rows.erase Q).erase M,
      nbr E (Function.update S.mass M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) u s
        = ∑ s ∈ (S.rows.erase Q).erase M, nbr E S.mass u s := fun u ↦
    sum_congr rfl fun s hs ↦ nbr_update_of_ne (ne_of_mem_erase hs) _ _
  refine ⟨mem_erase.mpr ⟨hQr.symm, h.mem_rows⟩, fun r v ↦ ?_, fun r ↦ ?_, fun r hr v hv ↦ ?_,
    fun r ↦ ?_, fun r ↦ ?_, fun r hr hr₀ ↦ ?_⟩
  · dsimp only
    rcases eq_or_ne r M with rfl | hrM
    · rw [Function.update_self]
      exact sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦ by split_ifs <;> simp [hτ]
    · rw [Function.update_of_ne hrM]
      exact h.mass_nonneg r v
  · dsimp only
    rcases eq_or_ne r M with rfl | hrM
    · rw [Function.update_self]
      have h1 := sum_merged_mul τ fun _ ↦ 1
      simp only [mul_one] at h1
      rw [h1]
      simp only [hτM, h.mass_sum]
    · rw [Function.update_of_ne hrM]
      exact h.mass_sum r
  · dsimp only at hr hv ⊢
    have hr' := mem_of_mem_erase hr
    rcases eq_or_ne r M with rfl | hrM
    · rw [Function.update_self] at hv
      rw [hmerged]
      obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hv
      obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
      split_ifs at hb with hab
      · exact hab ▸ hdeg a b hb
      · exact absurd rfl hb
    · rw [Function.update_of_ne hrM] at hv
      exact (hother r hr' hrM (ne_of_mem_erase hr) v).trans (h.degree r hr' v hv)
  · dsimp only
    rcases eq_or_ne r M with rfl | hrM
    · rw [Function.update_self]
      linarith [h.loss_nonneg r, h.loss_nonneg Q]
    · rw [Function.update_of_ne hrM]
      exact h.loss_nonneg r
  · dsimp only
    rcases eq_or_ne r M with rfl | hrM
    · rw [Function.update_self]
      linarith [h.gain_nonneg r, h.gain_nonneg Q]
    · rw [Function.update_of_ne hrM]
      exact h.gain_nonneg r
  · dsimp only at hr ⊢
    have hr' := mem_of_mem_erase hr
    rcases eq_or_ne r M with rfl | hrM
    · simp only [Function.update_self, hmerged]
      rw [sum_merged_mul]
      have h1 : ∑ v, ∑ w, τ v w * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass (v ∪ w) s ≤
          ∑ v, S.mass r v * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass v s +
          ∑ w, S.mass Q w * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass w s := by
        calc _ ≤ ∑ v, ∑ w, (τ v w * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass v s +
              τ v w * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass w s) := by
              refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
              rw [← mul_add, ← sum_add_distrib]
              exact mul_le_mul_of_nonneg_left
                (sum_le_sum fun s _ ↦ nbr_union_le h.mass_nonneg v w s) (hτ v w)
          _ = _ := by
              simp only [sum_add_distrib, ← sum_mul, hτM]
              rw [sum_comm (f := fun v w ↦
                τ v w * ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass w s)]
              simp only [← sum_mul, hτQ]
      have h2 := h.budget r hr' hr₀
      have h3 := h.budget Q hQ hQr
      have h4 : ∀ v, ∑ s ∈ S.rows.erase r, nbr E S.mass v s =
          nbr E S.mass v Q + ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass v s := fun v ↦ by
        rw [← add_sum_erase _ _ hQe, erase_right_comm]
      have h5 : ∀ v, ∑ s ∈ S.rows.erase Q, nbr E S.mass v s =
          nbr E S.mass v r + ∑ s ∈ (S.rows.erase Q).erase r, nbr E S.mass v s := fun v ↦ by
        rw [← add_sum_erase _ _ hMe]
      simp only [h4, mul_add, sum_add_distrib] at h2
      simp only [h5, mul_add, sum_add_distrib] at h3
      have h6 := sum_mul_nbr_comm hE S.mass Q r
      linarith
    · simp only [Function.update_of_ne hrM]
      have h1 : ∑ v, S.mass r v * ∑ s ∈ (S.rows.erase Q).erase r,
          nbr E (Function.update S.mass M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then τ v w else 0) v s ≤
          ∑ v, S.mass r v * ∑ s ∈ S.rows.erase r, nbr E S.mass v s :=
        sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (hother r hr' hrM (ne_of_mem_erase hr) v) (h.mass_nonneg r v)
      linarith [h.budget r hr' hr₀]

end MergeDense.Internal
