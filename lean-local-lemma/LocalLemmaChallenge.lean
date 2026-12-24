module

public import Mathlib

@[expose] public section

/-!
# Avoiding conflicts up to load one half: main statements

Independent random variables take values in any spaces, and some pairs of values of different
variables are in conflict. If for almost every value of each variable the probabilities of a
conflict with the other variables add up to at most one half, then with probability at least
`40 ^ (-n)` there is no conflict (`local_lemma`). For fixed `n`, lower bounds of this kind are
equivalent to lower bounds for the share of independent transversals in graphs of maximum degree
`d` on `n` rows of `2 * d` labels (`share_iff_prob`). The other two statements count colourings
from lists and matchings with one edge of each colour.

The statements use Mathlib only. The proofs are in `LocalLemmaSolution.lean`, which repeats the statements.
`Check.lean` contains them too, with seven more.
-/

namespace Main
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
    (1 / 40 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  sorry

end Probability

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
      c ≤ (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
  sorry

section Lists
variable {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)

/-- Proper colourings from lists of at least `2 * d` colours, each colour of a vertex in the lists
of at most `d` neighbours. -/
theorem listColourings_uniform {d : ℕ} (hd1 : 1 ≤ d) (hL : ∀ v, 2 * d ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 20) ^ Fintype.card V ≤
      #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} := by
  sorry

end Lists

section Matchings
variable {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι] (ends : W → Sym2 V) (colour : W → ι)

/-- A multigraph with edge set `W`, at most `D` edges at every vertex and at least `4 * (D - 1)`
edges of every colour: the matchings with one edge of each colour. -/
theorem rainbowMatchings_uniform {D : ℕ} (hD2 : 2 ≤ D) (hD : ∀ v, #{e | v ∈ ends e} ≤ D)
    (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (((D : ℝ) - 1) / 10) ^ Fintype.card ι ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} := by
  sorry

end Matchings

end Main
