module

public import LocalLemma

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

#print axioms Check.local_lemma
#print axioms Check.exists_local_lemma_two_pow
#print axioms Check.share_iff_prob
#print axioms Check.prob_ge_of_atoms
#print axioms Check.listColourings_uniform
#print axioms Check.exists_listColourings_two_mul_pow
#print axioms Check.listColourings_four
#print axioms Check.rainbowMatchings_uniform
#print axioms Check.rainbowMatchings_two
