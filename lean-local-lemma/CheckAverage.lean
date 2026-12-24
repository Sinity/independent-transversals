module

public import LocalLemma.Average

/-!
# A local lemma for loads of at most one quarter on average

This is Proposition 2 of the paper *Avoiding conflicts up to load one half*. The statement uses
Mathlib only.
-/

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
  have h := LocalLemmaAverage.two_mul_le hX hind hC hmeas fun i ↦ by
    have hl := fun j (hj : j ∈ univ.erase i) ↦
      LocalLemmaAverage.integral_load hX hind hmeas (ne_of_mem_erase hj).symm
    rw [← sum_congr rfl fun j hj ↦ (hl j hj).2, ← integral_finsetSum _ fun j hj ↦ (hl j hj).1]
    exact hsum i
  simpa [LocalLemmaAverage.free] using h

/-- The same with the probabilities of the conflicts. -/
theorem average_local_lemma' {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {X : ∀ i, Ω → E i} {C : ∀ i j, E i → E j → Prop} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∑ j ∈ univ.erase i, P.real {ω | C i j (X i ω) (X j ω)} ≤ 1 / 4) :
    2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  simpa [LocalLemmaAverage.free] using LocalLemmaAverage.two_mul_le hX hind hC hmeas hsum

end Check

#print axioms Check.average_local_lemma
#print axioms Check.average_local_lemma'
