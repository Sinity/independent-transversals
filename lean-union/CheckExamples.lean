module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Examples for the union condition, from Mathlib definitions only

There are rows of labels, `L 0`, `L 1`, ..., and a graph `G` on all labels. Two labels of different
rows are in conflict if they are adjacent. The union condition says: for every conflict `u v`, at
most `r` labels are in conflict with `u` or with `v`, where `r` is the number of labels in a row.

* `classes_count`: `n` classes with `s` labels in every row satisfy the condition for `r = n s`, and
  there are exactly `n! s ^ n` choices of one label from each row without conflict, for every `n`.
* `hexagon`: it is not enough that a label together with its conflicts has at most `r` labels.
* `octagon`: for two rows equality holds also without classes.
* `two_classes_not_stable`: the polynomial `Q` of two classes in two rows of four labels.
* `four_bits`: independence of any three rows is not enough.
-/

@[expose] public section

namespace UnionExamples

open Finset

/-- **Classes give equality, for every `n`.** `c` is the class of a label. -/
theorem classes_count {n s : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)]
    (G : SimpleGraph (Σ i, L i)) (c : (Σ i, L i) → Fin n)
    (size : ∀ i k, {a | c ⟨i, a⟩ = k}.ncard = s)
    (conflict : ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v)) :
    (∀ i, Nat.card (L i) = n * s) ∧
    (∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ n * s) ∧
    {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = n.factorial * s ^ n := by
  classical
  have size' (i : Fin n) (k : Fin n) : #{a | c ⟨i, a⟩ = k} = s := by
    rw [← size i k, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  refine ⟨fun i => ?_, fun u v huv hadj => ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← card_univ,
      card_eq_sum_card_fiberwise (f := fun a => c ⟨i, a⟩) (t := univ) fun _ _ => mem_univ _]
    simp [size']
  · have e : {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)} ⊆
        ((univ.sigma fun i => ({a | c ⟨i, a⟩ = c u} : Finset (L i)) : Finset (Σ i, L i)) :
          Set (Σ i, L i)) := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simpa using ((conflict u x h1.symm).mp h2).symm
      · simpa using ((conflict v x h1.symm).mp h2).symm.trans ((conflict u v huv).mp hadj).symm
    refine (Set.ncard_le_ncard e (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, card_sigma]
    simp [size']
  · have e : {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩} =
        (({x | Function.Injective fun i => c ⟨i, x i⟩} : Finset (∀ i, L i)) : Set (∀ i, L i)) := by
      ext x
      simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and]
      constructor
      · intro h i j hij
        by_contra hne
        exact h i j hne ((conflict _ _ hne).mpr hij)
      · intro h i j hne hadj
        exact hne (h ((conflict _ _ hne).mp hadj))
    rw [e, Set.ncard_coe_finset, card_eq_sum_card_fiberwise (f := fun x i => c ⟨i, x i⟩)
      (t := {f : Fin n → Fin n | Function.Injective f}) fun x hx => by simpa using hx]
    have fib (f : Fin n → Fin n) (hf : f ∈ ({f | Function.Injective f} : Finset (Fin n → Fin n))) :
        #{x ∈ ({x | Function.Injective fun i => c ⟨i, x i⟩} : Finset (∀ i, L i)) |
          (fun i => c ⟨i, x i⟩) = f} = s ^ n := by
      have e : {x ∈ ({x | Function.Injective fun i => c ⟨i, x i⟩} : Finset (∀ i, L i)) |
          (fun i => c ⟨i, x i⟩) = f} = Fintype.piFinset fun i => {a | c ⟨i, a⟩ = f i} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [show (fun i => c ⟨i, x i⟩) = f from funext h]
        exact (mem_filter.mp hf).2
      rw [e, Fintype.card_piFinset]
      simp [size']
    rw [sum_congr rfl fib, sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

/-- The cycle through `2 m` labels, alternately in two rows of `m` labels: label `a` of row `0` is
in conflict with the labels `a` and `a + 1` of row `1`. -/
def cycle (m : ℕ) [NeZero m] : SimpleGraph (Σ _ : Fin 2, Fin m) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)) ∨
    (v.1 = 0 ∧ u.1 = 1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1))
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> exact absurd (h1.symm.trans h2) (by decide)⟩

instance (m : ℕ) [NeZero m] : DecidableRel (cycle m).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The hexagon.** Two rows of three labels. A label together with its conflicts has only three
labels, but only `3` of the `9` choices are without conflict, less than one half. -/
theorem hexagon : (∀ u, #{x | x = u ∨ (cycle 3).Adj u x} = 3) ∧
    #{x : Fin 2 → Fin 3 | ∀ i j, i ≠ j → ¬ (cycle 3).Adj ⟨i, x i⟩ ⟨j, x j⟩} = 3 := by
  decide +kernel

/-- **The cycle of eight labels.** Two rows of four labels. The union condition holds, exactly half
of the `16` choices are without conflict, and the labels do not fall into classes such that two
labels of different rows are in conflict exactly if they are in the same class. -/
theorem octagon : (∀ u v, u.1 ≠ v.1 → (cycle 4).Adj u v →
      #{x | (x.1 ≠ u.1 ∧ (cycle 4).Adj u x) ∨ (x.1 ≠ v.1 ∧ (cycle 4).Adj v x)} ≤ 4) ∧
    2 * #{x : Fin 2 → Fin 4 | ∀ i j, i ≠ j → ¬ (cycle 4).Adj ⟨i, x i⟩ ⟨j, x j⟩} = 4 ^ 2 ∧
    ¬ ∃ (K : Type) (c : (Σ _ : Fin 2, Fin 4) → K),
      ∀ u v, u.1 ≠ v.1 → ((cycle 4).Adj u v ↔ c u = c v) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨K, c, h⟩
  -- The path 0, 1', 1, 2' would put `0` and `2'` into one class.
  have h1 := (h ⟨0, 0⟩ ⟨1, 1⟩ (by decide)).mp (by decide)
  have h2 := (h ⟨0, 1⟩ ⟨1, 1⟩ (by decide)).mp (by decide)
  have h3 := (h ⟨0, 1⟩ ⟨1, 2⟩ (by decide)).mp (by decide)
  exact absurd ((h ⟨0, 0⟩ ⟨1, 2⟩ (by decide)).mpr (h1.trans (h2.symm.trans h3))) (by decide)

/-- `Q`: the sum over all sets `S` of two labels without conflicts, possibly in one row, of the
product of `x (row of v) / m` over the labels `v` of `S`. There are two rows of `m` labels. -/
noncomputable def Q {m : ℕ} (G : SimpleGraph (Σ _ : Fin 2, Fin m)) [DecidableRel G.Adj]
    (x : Fin 2 → ℂ) : ℂ :=
  ∑ S ∈ univ.powersetCard 2 with ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v, ∏ v ∈ S, x v.1 / m

theorem Q_eq {m : ℕ} (G : SimpleGraph (Σ _ : Fin 2, Fin m)) [DecidableRel G.Adj] {a b : ℕ}
    (h0 : #{S ∈ univ.powersetCard 2 | (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      #{v ∈ S | v.1 = 0} = 2} = a)
    (h1 : #{S ∈ univ.powersetCard 2 | (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      #{v ∈ S | v.1 = 0} = 1} = b)
    (h2 : #{S ∈ univ.powersetCard 2 | (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      #{v ∈ S | v.1 = 0} = 0} = a) (x : Fin 2 → ℂ) :
    Q G x = (a * x 0 ^ 2 + b * (x 0 * x 1) + a * x 1 ^ 2) / m ^ 2 := by
  have e (S) (hS : S ∈ {S ∈ (univ : Finset (Σ _ : Fin 2, Fin m)).powersetCard 2 |
      ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v}) : ∏ v ∈ S, x v.1 / (m : ℂ) =
      (x 0 / m) ^ #{v ∈ S | v.1 = 0} * (x 1 / m) ^ (2 - #{v ∈ S | v.1 = 0}) := by
    have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have h := card_filter_add_card_filter_not (s := S) fun v => v.1 = 0
    rw [← prod_filter_mul_prod_filter_not S fun v => v.1 = 0,
      show 2 - #{v ∈ S | v.1 = 0} = #{v ∈ S | ¬ v.1 = 0} by omega]
    congr 1
    · exact prod_eq_pow_card fun v hv => by rw [(mem_filter.mp hv).2]
    · exact prod_eq_pow_card fun v hv => by rw [Fin.eq_one_of_ne_zero _ (mem_filter.mp hv).2]
  rw [Q, sum_congr rfl e, ← sum_fiberwise_of_maps_to (t := range 3)
    (g := fun S => #{v ∈ S | v.1 = 0}) fun S hS => by
      have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      have := card_filter_le S fun v => v.1 = 0
      exact mem_range.mpr (by omega)]
  have f (k : ℕ) : ∑ S ∈ {S ∈ (univ : Finset (Σ _ : Fin 2, Fin m)).powersetCard 2 |
      ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v} with #{v ∈ S | v.1 = 0} = k,
      (x 0 / (m : ℂ)) ^ #{v ∈ S | v.1 = 0} * (x 1 / m) ^ (2 - #{v ∈ S | v.1 = 0}) =
      #{S ∈ (univ : Finset (Σ _ : Fin 2, Fin m)).powersetCard 2 |
        (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ #{v ∈ S | v.1 = 0} = k} *
        ((x 0 / m) ^ k * (x 1 / m) ^ (2 - k)) := by
    rw [filter_filter, ← nsmul_eq_mul]
    exact sum_eq_card_nsmul fun S hS => by rw [(mem_filter.mp hS).2.2]
  simp only [f, sum_range_succ, range_zero, sum_empty, h0, h1, h2]
  ring

/-- Two rows of four labels and two classes, each with two labels in every row. -/
def twoClasses : SimpleGraph (Σ _ : Fin 2, Fin 4) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.val / 2 = v.2.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel twoClasses.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- For two classes `Q = (3 x² + 4 x y + 3 y²) / 8`, and it is not stable: it has a zero at which
both variables have positive imaginary part. -/
theorem two_classes_not_stable :
    (∀ x, Q twoClasses x = (3 * x 0 ^ 2 + 4 * (x 0 * x 1) + 3 * x 1 ^ 2) / 8) ∧
    ∃ x : Fin 2 → ℂ, (∀ i, 0 < (x i).im) ∧ Q twoClasses x = 0 := by
  have h (x : Fin 2 → ℂ) :
      Q twoClasses x = (3 * x 0 ^ 2 + 4 * (x 0 * x 1) + 3 * x 1 ^ 2) / 8 := by
    rw [Q_eq twoClasses (a := 6) (b := 8) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)]
    push_cast
    ring
  refine ⟨h, ![-(√5 : ℝ) + Complex.I, (√5 : ℝ) + Complex.I], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 4 : ℂ) * h5 + (5 / 4 : ℂ) * Complex.I_sq

/-- For the hexagon `Q = (x² + x y + y²) / 3`. -/
theorem hexagon_Q (x : Fin 2 → ℂ) :
    Q (cycle 3) x = (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) / 3 := by
  rw [Q_eq (cycle 3) (a := 3) (b := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  push_cast
  ring

/-- The conflicts between bits `0` and `1` and between bits `2` and `3` that are equal. -/
def bits : SimpleGraph (Σ _ : Fin 4, Fin 2) where
  Adj u v := u.1 ≠ v.1 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.2 = v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel bits.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Four bits.** Four rows of two labels, the values of four bits. Among the `8` choices with odd
sum any three bits take each of their `8` values exactly once, so they are independent and uniform.
Every label is in conflict with exactly one label, half of a row, and the union condition holds. But
every such choice contains exactly one conflict. -/
theorem four_bits : #{x : Fin 4 → Fin 2 | (∑ i, (x i).val) % 2 = 1} = 8 ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, #{x : Fin 4 → Fin 2 |
      (∑ i, (x i).val) % 2 = 1 ∧ x i = a ∧ x j = b ∧ x k = c} = 1) ∧
    (∀ u, #{x | bits.Adj u x} = 1) ∧
    (∀ u v, u.1 ≠ v.1 → bits.Adj u v →
      #{x | (x.1 ≠ u.1 ∧ bits.Adj u x) ∨ (x.1 ≠ v.1 ∧ bits.Adj v x)} ≤ 2) ∧
    ∀ x : Fin 4 → Fin 2, (∑ i, (x i).val) % 2 = 1 →
      #{e : Fin 4 × Fin 4 | e.1 < e.2 ∧ bits.Adj ⟨e.1, x e.1⟩ ⟨e.2, x e.2⟩} = 1 := by
  decide +kernel

end UnionExamples

#print axioms UnionExamples.classes_count
#print axioms UnionExamples.hexagon
#print axioms UnionExamples.octagon
#print axioms UnionExamples.two_classes_not_stable
#print axioms UnionExamples.hexagon_Q
#print axioms UnionExamples.four_bits
