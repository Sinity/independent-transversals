module

public import ClawFree.Mixed
public import EqualRows.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sums over choices without conflict

The vertices of a graph are divided into parts, `c v` is the part of `v`, and all edges lie inside
the parts. A sum over all `f : Fin n → V` without conflict is `mixed` of the numbers of independent
sets in the parts: first choose the part of every `f i`, then the vertices in each part.
-/

public section

namespace ClawFree

open EqualRows Finset

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {c : V → ι}
  {ν : V → ℝ}

omit [Fintype ι] in
private theorem card_cons {n : ℕ} (r j : ι) (φ : Fin n → ι) :
    #{i | Fin.cons (α := fun _ ↦ ι) r φ i = j} =
      if j = r then #{i | φ i = j} + 1 else #{i | φ i = j} := by
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact if_congr eq_comm rfl rfl

theorem mixed_ofFn {n : ℕ} : ∀ (b : ι → ℕ → ℝ) (u : Fin n → ι → ℝ),
    mixed b (List.ofFn u) = ∑ φ : Fin n → ι, (∏ i, u i (φ i)) * ∏ j, b j #{i | φ i = j} := by
  induction n with
  | zero => simp [mixed]
  | succ n ih =>
    intro b u
    rw [List.ofFn_succ, mixed_cons, ← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun φ _ ↦ ?_
    change _ = (∏ i, u i (Fin.cons (α := fun _ ↦ ι) r φ i)) *
      ∏ j, b j #{i | Fin.cons (α := fun _ ↦ ι) r φ i = j}
    simp only [card_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, shift]

/-- The weights of the vertices in the part `j`. -/
@[expose] def part (c : V → ι) (ν : V → ℝ) (j : ι) (v : V) : ℝ := if c v = j then ν v else 0

/-- The weighted number of sequences of `k` vertices of the part `j` without conflict. -/
@[expose] noncomputable def count (G : SimpleGraph V) (c : V → ι) (ν : V → ℝ) (j : ι) (k : ℕ) : ℝ :=
  k.factorial * indepSum G k (part c ν j)

open scoped Classical in
/-- Sequences without conflict are the orders of independent sets. -/
theorem sum_noConflict_prod (n : ℕ) (w : V → ℝ) :
    ∑ f : Fin n → V with NoConflict G f, ∏ i, w (f i) = n.factorial * indepSum G n w := by
  rw [indepSum, ← sum_noConflict]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [prod_image fun i _ j _ h ↦ (mem_filter.mp hf).2.injective h]

/-- No conflict, for any index set. -/
private def Apart {K : Type*} (G : SimpleGraph V) (g : K → V) : Prop :=
  ∀ i k, i ≠ k → g i ≠ g k ∧ ¬ G.Adj (g i) (g k)

open scoped Classical in
omit [Fintype ι] in
private theorem count_card {K : Type*} [Fintype K] {_ : DecidableEq K} (j : ι) :
    ∑ g : K → V, (if Apart G g then ∏ i, part c ν j (g i) else 0) =
      count G c ν j (Fintype.card K) := by
  rw [count, ← sum_noConflict_prod, sum_filter,
    ← ((Fintype.equivFin K).arrowCongr (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun g _ ↦ if_congr ?_ ?_ rfl
  · refine ⟨fun h i k hik ↦ h _ _ ((Fintype.equivFin K).symm.injective.ne hik), fun h i k hik ↦ ?_⟩
    simpa using h _ _ ((Fintype.equivFin K).injective.ne hik)
  · exact ((Fintype.equivFin K).symm.prod_comp fun i ↦ part c ν j (g i)).symm

/-- A choice of vertices for every part is a choice of vertices for all places. -/
private def glue {n : ℕ} (φ : Fin n → ι) : (∀ j, {i // φ i = j} → V) ≃ (Fin n → V) where
  toFun g i := g (φ i) ⟨i, rfl⟩
  invFun f _ i := f i
  left_inv g := by
    ext j ⟨i, hi⟩
    subst hi
    rfl
  right_inv _ := rfl

open scoped Classical in
private theorem prod_count (edges : ∀ u v, G.Adj u v → c u = c v) {n : ℕ} (φ : Fin n → ι) :
    ∏ j, count G c ν j #{i | φ i = j} =
      ∑ f : Fin n → V with NoConflict G f, if ∀ i, c (f i) = φ i then ∏ i, ν (f i) else 0 := by
  have h : ∀ j, count G c ν j #{i | φ i = j} =
      ∑ g : {i // φ i = j} → V, if Apart G g then ∏ i, part c ν j (g i) else 0 :=
    fun j ↦ by rw [count_card, Fintype.card_subtype]
  simp only [h]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (glue φ).symm.sum_comp, sum_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  have hprod : ∏ j, ∏ i : {i // φ i = j}, part c ν j (f i) =
      if ∀ i, c (f i) = φ i then ∏ i, ν (f i) else 0 := by
    have h : (if ∀ i, c (f i) = φ i then ∏ i, ν (f i) else 0) =
        ∏ i, if c (f i) = φ i then ν (f i) else 0 := by
      split_ifs with h
      · exact prod_congr rfl fun i _ ↦ (ite_eq_left (h i)).symm
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    rw [h, ← Fintype.prod_fiberwise φ]
    refine prod_congr rfl fun j _ ↦ prod_congr rfl fun i _ ↦ ?_
    rw [part, i.2]
  refine (Fintype.prod_ite_zero (p := fun j ↦ Apart G fun i : {i // φ i = j} ↦ f i)
    (f := fun j ↦ ∏ i : {i // φ i = j}, part c ν j (f i))).trans ?_
  rw [hprod]
  by_cases hφ : ∀ i, c (f i) = φ i
  · refine if_congr ⟨fun hf i k hik ↦ ?_, fun hf j i k hik ↦
      hf i k (Subtype.coe_injective.ne hik)⟩ rfl rfl
    by_cases h : φ i = φ k
    · exact hf (φ k) ⟨i, h⟩ ⟨k, rfl⟩ fun h' ↦ hik (congrArg Subtype.val h')
    · rw [← hφ, ← hφ] at h
      exact ⟨fun h' ↦ h (congrArg c h'), fun h' ↦ h (edges _ _ h')⟩
  · simp only [hφ, ite_false, ite_self]

open scoped Classical in
/-- **Factorisation.** -/
theorem sum_noConflict_eq_mixed (edges : ∀ u v, G.Adj u v → c u = c v) {n : ℕ}
    (u : Fin n → ι → ℝ) :
    ∑ f : Fin n → V with NoConflict G f, ∏ i, (u i (c (f i)) * ν (f i)) =
      mixed (count G c ν) (List.ofFn u) := by
  simp only [mixed_ofFn, prod_count edges, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [Fintype.sum_eq_single fun i ↦ c (f i)]
  · rw [ite_eq_left fun _ ↦ rfl, prod_mul_distrib]
  · intro φ hφ
    rw [ite_eq_right fun h ↦ hφ (funext fun i ↦ (h i).symm), mul_zero]

end ClawFree
