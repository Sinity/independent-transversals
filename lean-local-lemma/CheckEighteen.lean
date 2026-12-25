module

public import ConstantEighteen

/-!
# The bounds of the paper *Avoiding conflicts up to load one half*, with the constant 18

The statements use Mathlib only.
-/

@[expose] public section

namespace CheckEighteen

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

/-- **Theorem 1.** The variables `X i` are independent, and `C i j x y` says that the values `x` of
`X i` and `y` of `X j` are in conflict. If for almost every value of `X i` the probabilities of a
conflict with the other variables have sum at most `1 / 2`, then with probability at least
`18 ^ (-n)` there is no conflict. -/
theorem local_lemma {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
    {C : ∀ i j, E i → E j → Prop} (measurable : ∀ i, Measurable (X i)) (indep : iIndepFun X P)
    (symm : ∀ i j x y, C i j x y → C j i y x)
    (measurableSet : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (load : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 18 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  LocalLemma.local_lemma_eighteen measurable indep symm measurableSet load

/-- **Theorem 7**, the bound for all `d`. The lists have at least `2 * d` colours, and each colour
of a vertex is in the lists of at most `d` neighbours. -/
theorem listColourings_uniform {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V)
    (L : V → Finset C) {d : ℕ} (pos : 1 ≤ d) (lists : ∀ v, 2 * d ≤ #(L v))
    (degree : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 9) ^ Fintype.card V ≤
      #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.listColourings_nine H L pos lists degree

/-- **Theorem 8**, the bound for all `D`. A multigraph with the set of edges `W` has at most `D`
edges at every vertex and at least `4 * (D - 1)` edges of every colour. The matchings with one edge
of each colour are counted. -/
theorem rainbowMatchings_uniform {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    (ends : W → Sym2 V) (colour : W → ι) {D : ℕ} (two_le : 2 ≤ D)
    (degree : ∀ v, #{e | v ∈ ends e} ≤ D) (colours : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (2 * ((D : ℝ) - 1) / 9) ^ Fintype.card ι ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} :=
  LocalLemma.rainbowMatchings_nine ends colour two_le degree colours

/-- **Finite sets.** One value is chosen from each of the finite sets `V i`, and `C i j x y` says
that the values `x` of `V i` and `y` of `V j` are in conflict. If for every value the shares of the
values of the other sets in conflict with it have sum at most `1 / 2`, then at least
`∏ i, |V i| / 18` choices have no conflict. -/
theorem uniform_choices {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    {C : ∀ i j, V i → V j → Prop} (symm : ∀ i j x y, C i j x y → C j i y x)
    (half : ∀ i x, ∑ j ∈ univ.erase i, (#{y | C i j x y} : ℝ) / Fintype.card (V j) ≤ 1 / 2) :
    ∏ i, (Fintype.card (V i) : ℝ) / 18 ≤
      #{x : ∀ i, V i | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} :=
  LocalLemma.uniform_choices_eighteen symm half

/-- **List colourings.** For each colour `a` in the list of a vertex `v`, the numbers `1 / |L w|`
have sum at most `1 / 2` over the neighbours `w` of `v` with `a` in their list. Then there are at
least `∏ v, |L v| / 18` proper colourings from the lists. -/
theorem listColourings {V : Type*} [Fintype V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)
    (half : ∀ v, ∀ a ∈ L v, ∑ w with H.Adj v w ∧ a ∈ L w, 1 / (#(L w) : ℝ) ≤ 1 / 2) :
    ∏ v, (#(L v) : ℝ) / 18 ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.listColourings_eighteen H L half

end CheckEighteen

#print axioms CheckEighteen.local_lemma
#print axioms CheckEighteen.listColourings_uniform
#print axioms CheckEighteen.rainbowMatchings_uniform
#print axioms CheckEighteen.uniform_choices
#print axioms CheckEighteen.listColourings
