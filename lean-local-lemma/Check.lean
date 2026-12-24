module

public import LocalLemma
public import LoadLimits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A local lemma with threshold one half, and corollaries

The statements below use Mathlib only.
-/

namespace Check
open MeasureTheory ProbabilityTheory Finset
open scoped Classical

section Probability
variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
  {C : ∀ i j, E i → E j → Prop}

/-- `C i j x y` says that the values `x` of `X i` and `y` of `X j` are in conflict. If for almost
every value of `X i` the probabilities of a conflict with the other variables sum to at most one
half, then with probability at least `40 ^ (-n)` there is no conflict. -/
theorem local_lemma (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 40 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  LocalLemma.local_lemma hX hind hC hmeas hsum

end Probability

/-- If moreover no conflict with a single variable is more likely than an absolute constant `ε`, the
probability is at least `2 ^ (1 - n)`. -/
theorem exists_local_lemma_two_pow : ∃ ε : ℝ, 0 < ε ∧
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
      {C : ∀ i j, E i → E j → Prop}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i j x y, C i j x y → C j i y x) →
      (∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) →
      (∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) →
      (∀ i j, j ≠ i → ∀ᵐ ω ∂P, P.real {ω' | C i j (X i ω) (X j ω')} ≤ ε) →
      2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  LocalLemma.exists_local_lemma_two_pow

/-- For fixed `n`, two statements are equivalent: every graph on `n` rows of `2 * d` labels with
maximum degree at most `d` has at least the share `c` of independent transversals, for all `d`; and
independent values with conflict sums at most one half have no conflict with probability at least
`c`. -/
theorem share_iff_prob (n : ℕ) (c : ℝ) :
    (∀ d : ℕ, 1 ≤ d → ∀ G : SimpleGraph (Fin n × Fin (2 * d)), (∀ v, #{w | G.Adj v w} ≤ d) →
      c * (2 * d : ℝ) ^ n ≤
        #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}) ↔
    ∀ (E : Fin n → Type) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (μ i)] (C : ∀ i j, E i → E j → Prop),
      (∀ i j x y, C i j x y → C j i y x) →
      (∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) →
      (∀ i, ∀ᵐ x ∂μ i, ∑ j ∈ univ.erase i, (μ j).real {y | C i j x y} ≤ 1 / 2) →
      c ≤ (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} :=
  LocalLemma.share_iff_prob n c

section Atoms
variable {ι : Type*} [Fintype ι] {Λ : ι → Type*} [∀ i, Fintype (Λ i)] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [∀ i, MeasurableSpace (Λ i)]
  [∀ i, MeasurableSingletonClass (Λ i)] {X : ∀ i, Ω → Λ i}

/-- The same with a fixed `d`: in a finite conflict graph of maximum degree at most `d`, independent
labels with no probability above `1 / (2 * d)` have no conflict with probability at least `c`, if
`c` is a lower bound for the share of independent transversals for this `d`. -/
theorem prob_ge_of_atoms (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (K : ∀ i j, Λ i → Λ j → Prop) (hK : ∀ i j x y, K i j x y → K j i y x) {d : ℕ} (hd : 1 ≤ d)
    {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), (∀ v, #{w | G.Adj v w} ≤ d) →
      c * (2 * d : ℝ) ^ Fintype.card ι ≤ #{f : Fin (Fintype.card ι) → Fin (2 * d) |
        ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)})
    (hdeg : ∀ i x, #{q : Σ j, Λ j | q.1 ≠ i ∧ K i q.1 x q.2} ≤ d)
    (hatom : ∀ i x, P.real {ω | X i ω = x} ≤ 1 / (2 * d)) :
    c ≤ P.real {ω | ∀ i j, i ≠ j → ¬ K i j (X i ω) (X j ω)} :=
  LocalLemma.prob_ge_of_atoms K hX hind hK hd h hdeg hatom

end Atoms

section Lists
variable {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)

/-- Proper colourings from lists of at least `2 * d` colours, each colour of a vertex in the lists
of at most `d` neighbours. -/
theorem listColourings_uniform {d : ℕ} (hd1 : 1 ≤ d) (hL : ∀ v, 2 * d ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 20) ^ Fintype.card V ≤
      #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.listColourings_uniform H L hd1 hL hd

/-- Lists of at least four colours, `d = 2`. -/
theorem listColourings_four (hL : ∀ v, 4 ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ 2) :
    2 ^ (Fintype.card V + 1) ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.listColourings_four H L hL hd

end Lists

/-- At least `2 * d ^ n` list colourings for all large `d`. -/
theorem exists_listColourings_two_mul_pow : ∃ D : ℕ, ∀ d, D ≤ d →
    ∀ {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C),
      (∀ v, 2 * d ≤ #(L v)) → (∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) →
      2 * d ^ Fintype.card V ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.exists_listColourings_two_mul_pow

section Matchings
variable {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι] (ends : W → Sym2 V) (colour : W → ι)

/-- A multigraph with edge set `W`, at most `D` edges at every vertex and at least `4 * (D - 1)`
edges of every colour: the matchings with one edge of each colour. -/
theorem rainbowMatchings_uniform {D : ℕ} (hD2 : 2 ≤ D) (hD : ∀ v, #{e | v ∈ ends e} ≤ D)
    (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (((D : ℝ) - 1) / 10) ^ Fintype.card ι ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} :=
  LocalLemma.rainbowMatchings_uniform ends colour hD2 hD hc

/-- At most two edges at every vertex and at least four edges of every colour. -/
theorem rainbowMatchings_two (hD : ∀ v, #{e | v ∈ ends e} ≤ 2)
    (hc : ∀ i, 4 ≤ #{e | colour e = i}) :
    2 ^ (Fintype.card ι + 1) ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} :=
  LocalLemma.rainbowMatchings_two ends colour hD hc

end Matchings
end Check

/-!
## Two limits for the loads

There are finitely many independent variables, one for each row in `I`, and each variable is uniform
on the set `V`. The pair `(i, a)` is the label `a` of the row `i`, and labels are in conflict if
they are adjacent in `G`. There are systems in which every choice of one label from each row has a
conflict, so the probability of no conflict is `0`, although

* every label has the load `m / (2 * m - 1)`, for any given `m ≥ 1`;
* every row has average load at most `s`, for any given `s > 1 / 4`.
-/

namespace LoadLimits

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V]

/-- The load of the label `a` of the row `i`: the expected number of conflicts with the random
labels of the other rows. -/
noncomputable def load (G : SimpleGraph (I × V)) (i : I) (a : V) : ℝ :=
  ∑ j ∈ univ.erase i, (#{b | G.Adj (i, a) (j, b)} : ℝ) / Fintype.card V

/-- The mean load of the random label of the row `i`. -/
noncomputable def averageLoad (G : SimpleGraph (I × V)) (i : I) : ℝ :=
  (∑ a, load G i a) / Fintype.card V

theorem load_eq {G : SimpleGraph (I × V)} (row : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (i : I) (a : V) :
    load G i a = (∑ j, #{b | G.Adj (i, a) (j, b)} : ℕ) / Fintype.card V := by
  rw [← add_sum_erase _ _ (mem_univ i), load, ← sum_div]
  simp [row]

/-- **Every load slightly above one half.** For `m ≥ 1` there are `2 * m` rows of `2 * m - 1` labels
such that every label has the load `m / (2 * m - 1)` and every choice has a conflict. -/
theorem exists_load_eq (m : ℕ) (hm : 1 ≤ m) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (G : SimpleGraph (I × V)),
      Fintype.card I = 2 * m ∧ Fintype.card V = 2 * m - 1 ∧
      (∀ i a, load G i a = m / (2 * m - 1)) ∧
      ∀ x : I → V, ∃ i j, i ≠ j ∧ G.Adj (i, x i) (j, x j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hV : Fintype.card (Half.Label n) = 2 * (n + 1) - 1 := by simp; omega
  refine ⟨Half.Row n, Half.Label n, inferInstance, inferInstance,
    Half.graph n, by simp, hV, fun i a => ?_, fun x => ?_⟩
  · rw [load_eq Half.not_adj_row, Half.card_conflicts, hV,
      Nat.cast_sub (by omega)]
    push_cast
    rfl
  · obtain ⟨i, j, h⟩ := Half.exists_adj x
    refine ⟨i, j, ?_, h⟩
    rintro rfl
    exact Half.not_adj_row _ _ _ h

/-- **Average loads slightly above one quarter.** For `s > 1 / 4` there are finitely many rows of
`N` labels with average loads at most `s` such that every choice has a conflict. -/
theorem exists_averageLoad_le (s : ℝ) (hs : 1 / 4 < s) :
    ∃ (N : ℕ) (I : Type) (_ : Fintype I) (G : SimpleGraph (I × Fin N)), 0 < N ∧
      (∀ i, averageLoad G i ≤ s) ∧
      ∀ x : I → Fin N, ∃ i j, i ≠ j ∧ G.Adj (i, x i) (j, x j) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (s - 1 / 4))
  rw [div_lt_iff₀ (by linarith)] at hk
  -- rows of `N = 2 * m - 1` labels with `m = k + 1`
  obtain ⟨I, _, G, hG, hx⟩ := Quarter.exists_system (N := 2 * k + 1) (m := k + 1) (by ring)
  refine ⟨2 * k + 1, I, inferInstance, G, by omega, fun i => ?_, fun x => ?_⟩
  · have h : ∑ a, ∑ j ∈ univ.erase i, (#{b | G.Adj (i, a) (j, b)} : ℝ) ≤
        (k + 1) ^ 2 + (2 * k + 1) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (hG i)
      push_cast at h
      exact le_trans (sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => Nat.cast_nonneg _) h
    have hN : (0 : ℝ) < 2 * k + 1 := by positivity
    simp only [averageLoad, load, ← sum_div, Fintype.card_fin]
    push_cast
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨i, j, h⟩ := hx x
    refine ⟨i, j, ?_, h⟩
    rintro rfl
    exact G.loopless.irrefl _ h

end LoadLimits

#print axioms Check.local_lemma
#print axioms Check.exists_local_lemma_two_pow
#print axioms Check.share_iff_prob
#print axioms Check.prob_ge_of_atoms
#print axioms Check.listColourings_uniform
#print axioms Check.exists_listColourings_two_mul_pow
#print axioms Check.listColourings_four
#print axioms Check.rainbowMatchings_uniform
#print axioms Check.rainbowMatchings_two
#print axioms LoadLimits.exists_load_eq
#print axioms LoadLimits.exists_averageLoad_le
