module

public import Prescribed

/-!
# The verified statements, from Mathlib definitions only

There are finitely many rows of labels, `L i` for `i : ι`, and a graph `G` on all labels. Two
labels in different rows are in conflict if they are adjacent; edges inside a row play no role. A
partial transversal is a set of labels without conflict that has at most one label in every row. A
random one is given by its probabilities `μ S`. A transversal is a choice `f` of one label from
every row without conflict, and a random one is given by its probabilities `ν f`.

* `prescribed_partial`: let `p ≥ 0` have sum at most `1` in every row, and let the labels in
  conflict with `x` or with `y` have weight at most `1` for all `x`, `y` in conflict with positive
  weights. Then some random partial transversal contains every label `v` with probability `p v`.
* `prescribed`: if the sums are `1`, there is a random transversal with these probabilities.
* `uniform`: if every row has `r` labels, and at most `r` labels are in conflict with `x` or with
  `y` for all `x`, `y` in conflict, then some random transversal is uniform in every row.

In the next three theorems the rows can have different sizes. The assumption `union` says: if `x`
and `y` are in conflict, then the number of labels in conflict with `x` or with `y` is at most the
size of the row of `x` and at most the size of the row of `y`.

* `half`: some random partial transversal contains every label with half of the probability `1 /
  size`.
* `avoiding`: if the shares of a set `C` in the rows have sum less than `1`, then some transversal
  contains no label of `C`.
* `small_rows`: if every label outside the largest rows has at most one conflict, then some random
  transversal is uniform in every row.

* `few_conflicts`: let `k` be `1` or `2`. If every label in a row of `s` labels has at most `k`
  and at most `s - k` conflicts, then some random transversal is uniform in every row.

The theorems `avoiding`, `small_rows` and `few_conflicts` assume that no row is empty, since
otherwise there is no transversal at all.

Two general theorems on the independence complex, in terms of chains modulo `2`, are in
`Prescribed/TopologicalHall.lean`.
-/

@[expose] public section

namespace PrescribedCheck
open Finset

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Fintype (L i)]

open scoped Classical in
/-- **Prescribed probabilities**, for partial transversals. -/
theorem prescribed_partial (G : SimpleGraph (Σ i, L i)) (p : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ p v) (rows : ∀ i, ∑ a, p ⟨i, a⟩ ≤ 1)
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y → 0 < p x → 0 < p y →
      ∑ v with (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v), p v ≤ 1) :
    ∃ μ : Finset (Σ i, L i) → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧
      (∀ S, μ S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 ≠ y.1 ∧ ¬G.Adj x y) ∧
      ∀ v, ∑ S with v ∈ S, μ S = p v := by
  obtain ⟨μ, law, hμ⟩ := Prescribed.exists_law (G := G.conflicts) (row := Sigma.fst)
    nonneg (fun i => (Prescribed.sum_row p i).trans_le (rows i))
    fun x y hxy hx hy => (congrArg (∑ v ∈ ·, p v) (SimpleGraph.filter_conflicts_or G x y)).trans_le
      (union x y hxy.1.symm hxy.2 hx hy)
  refine ⟨μ, law.nonneg, law.total, fun S hS x hx y hy hne => ?_, hμ⟩
  have h := Prescribed.mem_partials.1 (by_contra fun h => hS (law.supp S h))
  have hrow : x.1 ≠ y.1 := fun e => hne (h.inj x hx y hy e)
  exact ⟨hrow, fun e => h.indep x hx y hy ⟨hrow.symm, e⟩⟩

open scoped Classical in
/-- **Prescribed probabilities.** -/
theorem prescribed (G : SimpleGraph (Σ i, L i)) (p : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ p v) (rows : ∀ i, ∑ a, p ⟨i, a⟩ = 1)
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y → 0 < p x → 0 < p y →
      ∑ v with (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v), p v ≤ 1) :
    ∃ ν : (∀ i, L i) → ℝ, (∀ f, 0 ≤ ν f) ∧ ∑ f, ν f = 1 ∧
      (∀ f, ν f ≠ 0 → ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩) ∧
      ∀ i a, ∑ f with f i = a, ν f = p ⟨i, a⟩ :=
  Prescribed.exists_choice rows <| Prescribed.exists_law (G := G.conflicts)
    (row := Sigma.fst) nonneg (fun i => ((Prescribed.sum_row p i).trans (rows i)).le)
    fun x y hxy hx hy => (congrArg (∑ v ∈ ·, p v) (SimpleGraph.filter_conflicts_or G x y)).trans_le
      (union x y hxy.1.symm hxy.2 hx hy)

open scoped Classical in
/-- **Equal row sizes.** -/
theorem uniform (G : SimpleGraph (Σ i, L i)) (r : ℕ) (hr : 0 < r)
    (size : ∀ i, Fintype.card (L i) = r)
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y →
      #{v | (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v)} ≤ r) :
    ∃ ν : (∀ i, L i) → ℝ, (∀ f, 0 ≤ ν f) ∧ ∑ f, ν f = 1 ∧
      (∀ f, ν f ≠ 0 → ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩) ∧
      ∀ i a, ∑ f with f i = a, ν f = 1 / r := by
  have pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine prescribed G (fun _ => 1 / r) (fun _ => by positivity) (fun i => ?_)
    fun x y hrow hxy _ _ => ?_
  · rw [sum_const, card_univ, size, nsmul_eq_mul, mul_one_div_cancel pos.ne']
  · rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one pos]
    exact_mod_cast union x y hrow hxy

open scoped Classical in
/-- **Half of the probabilities**, for rows of different sizes. -/
theorem half (G : SimpleGraph (Σ i, L i))
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y →
      #{v | (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v)} ≤
        min (Fintype.card (L x.1)) (Fintype.card (L y.1))) :
    ∃ μ : Finset (Σ i, L i) → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧
      (∀ S, μ S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 ≠ y.1 ∧ ¬G.Adj x y) ∧
      ∀ v, ∑ S with v ∈ S, μ S = 1 / (2 * Fintype.card (L v.1)) := by
  obtain ⟨μ, law, hμ⟩ := Prescribed.exists_law_half (G := G.conflicts)
    (row := Sigma.fst) fun x y hxy => by
      rw [Prescribed.size_fst, Prescribed.size_fst, SimpleGraph.filter_conflicts_or]
      exact union x y hxy.1.symm hxy.2
  refine ⟨μ, law.nonneg, law.total, fun S hS x hx y hy hne => ?_, fun v => (hμ v).trans ?_⟩
  · have h := Prescribed.mem_partials.1 (by_contra fun h => hS (law.supp S h))
    have hrow : x.1 ≠ y.1 := fun e => hne (h.inj x hx y hy e)
    exact ⟨hrow, fun e => h.indep x hx y hy ⟨hrow.symm, e⟩⟩
  · rw [Prescribed.size_fst, one_div, mul_inv, mul_comm, div_eq_mul_inv]

open scoped Classical in
/-- **Avoiding a small set**, for rows of different sizes. -/
theorem avoiding (G : SimpleGraph (Σ i, L i)) [∀ i, Nonempty (L i)]
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y →
      #{v | (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v)} ≤
        min (Fintype.card (L x.1)) (Fintype.card (L y.1)))
    (C : ∀ i, Finset (L i)) (small : ∑ i, (#(C i) : ℝ) / Fintype.card (L i) < 1) :
    ∃ f : ∀ i, L i, (∀ i, f i ∉ C i) ∧ ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩ := by
  obtain ⟨S, avoid, indep, one⟩ := Prescribed.exists_transversal_avoiding
    (G := G.conflicts) (row := Sigma.fst) (C := univ.sigma C)
    (fun x y hxy => by
      rw [Prescribed.size_fst, Prescribed.size_fst, SimpleGraph.filter_conflicts_or]
      exact union x y hxy.1.symm hxy.2)
    (fun i => ⟨⟨i, Classical.arbitrary _⟩, rfl⟩) (by
      have share : ∀ i, ∑ a ∈ C i, (Prescribed.size Sigma.fst (⟨i, a⟩ : Σ i, L i) : ℝ)⁻¹ =
          #(C i) / Fintype.card (L i) := fun i => by
        have h : ∀ a ∈ C i, (Prescribed.size Sigma.fst (⟨i, a⟩ : Σ i, L i) : ℝ)⁻¹ =
            (Fintype.card (L i) : ℝ)⁻¹ := fun a _ =>
          congrArg (fun n : ℕ => (n : ℝ)⁻¹) (Prescribed.size_fst ⟨i, a⟩)
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [sum_sigma]
      exact (sum_congr rfl fun i _ => share i).trans_lt small)
  have label : ∀ i, ∃ a, (⟨i, a⟩ : Σ i, L i) ∈ S := by
    intro i
    obtain ⟨⟨j, a⟩, ⟨hv, rfl⟩, -⟩ := one i
    exact ⟨a, hv⟩
  choose f hf using label
  refine ⟨f, fun i hi => ?_, fun i j hij h => indep _ (hf i) _ (hf j) ⟨hij.symm, h⟩⟩
  exact disjoint_left.1 avoid (hf i) (mem_sigma.2 ⟨mem_univ i, hi⟩)

open scoped Classical in
/-- **Rows of different sizes**, with at most one conflict for every label outside the largest
rows. -/
theorem small_rows (G : SimpleGraph (Σ i, L i)) [∀ i, Nonempty (L i)]
    (union : ∀ x y, x.1 ≠ y.1 → G.Adj x y →
      #{v | (v.1 ≠ x.1 ∧ G.Adj x v) ∨ (v.1 ≠ y.1 ∧ G.Adj y v)} ≤
        min (Fintype.card (L x.1)) (Fintype.card (L y.1)))
    (small : ∀ x : Σ i, L i, (∃ j, Fintype.card (L x.1) < Fintype.card (L j)) →
      #{v | v.1 ≠ x.1 ∧ G.Adj x v} ≤ 1) :
    ∃ ν : (∀ i, L i) → ℝ, (∀ f, 0 ≤ ν f) ∧ ∑ f, ν f = 1 ∧
      (∀ f, ν f ≠ 0 → ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩) ∧
      ∀ i a, ∑ f with f i = a, ν f = 1 / Fintype.card (L i) := by
  refine Prescribed.exists_choice (p := fun v => 1 / Fintype.card (L v.1)) (fun i => ?_) ?_
  · change ∑ _a : L i, 1 / (Fintype.card (L i) : ℝ) = 1
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · obtain ⟨μ, law, hμ⟩ := Prescribed.exists_law_of_small_rows (G := G.conflicts)
      (row := Sigma.fst) (b := univ.sup fun i => Fintype.card (L i))
      (fun x y hxy => by
        rw [Prescribed.size_fst, Prescribed.size_fst, SimpleGraph.filter_conflicts_or]
        exact union x y hxy.1.symm hxy.2)
      (fun v => by
        rw [Prescribed.size_fst]
        exact le_sup (f := fun i => Fintype.card (L i)) (mem_univ v.1))
      fun v hv => by
        rw [Prescribed.size_fst, Finset.lt_sup_iff] at hv
        obtain ⟨j, -, hj⟩ := hv
        rw [SimpleGraph.filter_conflicts]
        exact small v ⟨j, hj⟩
    exact ⟨μ, law, fun v => by rw [hμ, Prescribed.size_fst, one_div]⟩

open scoped Classical in
/-- **At most one or two conflicts.** -/
theorem few_conflicts (G : SimpleGraph (Σ i, L i)) [∀ i, Nonempty (L i)] (k : ℕ)
    (hk : k = 1 ∨ k = 2)
    (few : ∀ x : Σ i, L i, #{v | v.1 ≠ x.1 ∧ G.Adj x v} ≤ k ∧
      #{v | v.1 ≠ x.1 ∧ G.Adj x v} + k ≤ Fintype.card (L x.1)) :
    ∃ ν : (∀ i, L i) → ℝ, (∀ f, 0 ≤ ν f) ∧ ∑ f, ν f = 1 ∧
      (∀ f, ν f ≠ 0 → ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩) ∧
      ∀ i a, ∑ f with f i = a, ν f = 1 / Fintype.card (L i) := by
  refine Prescribed.exists_choice (p := fun v => 1 / Fintype.card (L v.1)) (fun i => ?_) ?_
  · change ∑ _a : L i, 1 / (Fintype.card (L i) : ℝ) = 1
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · obtain ⟨μ, law, hμ⟩ := Prescribed.attains_of_few_conflicts (G := G.conflicts)
      (row := Sigma.fst) (k := k) (by omega) (by omega) univ fun v _ => by
        change _ ∧ _ ≤ Prescribed.size Sigma.fst v
        rw [Prescribed.size_fst, SimpleGraph.filter_conflicts]
        exact few v
    refine ⟨μ, law, fun v => (hμ v).trans ?_⟩
    change (if v ∈ univ then (Prescribed.size Sigma.fst v : ℝ)⁻¹ else 0) = _
    rw [Prescribed.size_fst, one_div, ite_eq_left (mem_univ v)]

end PrescribedCheck

#print axioms PrescribedCheck.prescribed_partial
#print axioms PrescribedCheck.prescribed
#print axioms PrescribedCheck.uniform
#print axioms PrescribedCheck.half
#print axioms PrescribedCheck.avoiding
#print axioms PrescribedCheck.small_rows
#print axioms PrescribedCheck.few_conflicts
