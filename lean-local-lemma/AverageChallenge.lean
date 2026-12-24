module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

/-! The statements of `CheckAverage.lean` without proofs, for Comparator. -/

@[expose] public section

namespace Check

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

/-- `C i j x y` says that the values `x` of `X i` and `y` of `X j` are in conflict. The load of a
value of `X i` is the sum of the probabilities of a conflict with the other variables. If the mean of
the load is at most one quarter for every `i`, then with probability at least `2 ^ (1 - n)` there is
no conflict. -/
theorem average_local_lemma {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {X : ∀ i, Ω → E i} {C : ∀ i j, E i → E j → Prop} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∫ ω, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ∂P ≤ 1 / 4) :
    2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  sorry

/-- The same with the probabilities of the conflicts. -/
theorem average_local_lemma' {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {X : ∀ i, Ω → E i} {C : ∀ i j, E i → E j → Prop} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∑ j ∈ univ.erase i, P.real {ω | C i j (X i ω) (X j ω)} ≤ 1 / 4) :
    2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  sorry

end Check
