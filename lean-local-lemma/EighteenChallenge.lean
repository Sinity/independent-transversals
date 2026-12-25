module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Independence.Basic

/-!
# The bounds of the paper *Avoiding conflicts up to load one half*, with the constant 18

The statements of `CheckEighteen.lean` without proofs, for Comparator.
-/

@[expose] public section

namespace CheckEighteen

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

theorem local_lemma {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
    {C : ∀ i j, E i → E j → Prop} (measurable : ∀ i, Measurable (X i)) (indep : iIndepFun X P)
    (symm : ∀ i j x y, C i j x y → C j i y x)
    (measurableSet : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (load : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 18 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  sorry

theorem listColourings_uniform {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V)
    (L : V → Finset C) {d : ℕ} (pos : 1 ≤ d) (lists : ∀ v, 2 * d ≤ #(L v))
    (degree : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 9) ^ Fintype.card V ≤
      #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} := by
  sorry

theorem rainbowMatchings_uniform {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    (ends : W → Sym2 V) (colour : W → ι) {D : ℕ} (two_le : 2 ≤ D)
    (degree : ∀ v, #{e | v ∈ ends e} ≤ D) (colours : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (2 * ((D : ℝ) - 1) / 9) ^ Fintype.card ι ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} := by
  sorry

theorem uniform_choices {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    {C : ∀ i j, V i → V j → Prop} (symm : ∀ i j x y, C i j x y → C j i y x)
    (half : ∀ i x, ∑ j ∈ univ.erase i, (#{y | C i j x y} : ℝ) / Fintype.card (V j) ≤ 1 / 2) :
    ∏ i, (Fintype.card (V i) : ℝ) / 18 ≤
      #{x : ∀ i, V i | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
  sorry

theorem listColourings {V : Type*} [Fintype V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)
    (half : ∀ v, ∀ a ∈ L v, ∑ w with H.Adj v w ∧ a ∈ L w, 1 / (#(L w) : ℝ) ≤ 1 / 2) :
    ∏ v, (#(L v) : ℝ) / 18 ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} := by
  sorry

end CheckEighteen
