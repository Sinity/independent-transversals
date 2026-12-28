import Helpers.Main
import LocalLemma.Corollaries
import LocalLemma.Variables

/-!
# Independent choices with load one half

Two theorems are joined here. `Helpers.uniform_count_471` says that `n` rows of `2 * d` labels, with
at most `d` neighbours at every label, have more than `(d / 4.71) ^ n` independent transversals.
`LocalLemma.prob_ge_of_manyTransversals_one` turns such a share into a bound for independent
variables with any distributions. With `2 * 4.71 = 9.42` this gives

* `local_lemma`: load at most `1 / 2` at almost every value leaves no conflict with probability at
  least `9.42 ^ (-n)`,
* `uniform_choices`, `listColourings`: finite sets and lists of any sizes,
* `listColourings_uniform`, `rainbowMatchings_uniform`: the bounds `(d / 4.71) ^ n` and
  `(2 * (D - 1) / 4.71) ^ n`.
-/

namespace HalfLoad

open MeasureTheory ProbabilityTheory Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- The share of the independent transversals among all choices is at least `9.42 ^ (-n)`. -/
theorem manyTransversals (n : ℕ) : LocalLemma.ManyTransversals n 1 ((1 / 9.42) ^ n) := by
  intro d hd G hG _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LocalLemma.transversalCount_zero]
  · refine le_trans (le_of_eq ?_) (Helpers.uniform_count_471 hn hd G hG).le
    rw [← mul_pow]
    congr 1
    norm_num
    ring

section Probability

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
  {C : ∀ i j, E i → E j → Prop}

/-- The variables `X i` are independent, and `C i j x y` says that the values `x` of `X i` and `y`
of `X j` are in conflict. If for almost every value of `X i` the probabilities of a conflict with
the other variables have sum at most `1 / 2`, then with probability at least `9.42 ^ (-n)` there is
no conflict. -/
theorem local_lemma (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 9.42 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  LocalLemma.prob_ge_of_manyTransversals_one hX hind hC hmeas (manyTransversals _) hsum

end Probability

/-- List colourings: at least `(d / 4.71) ^ n` for every `d ≥ 1`. -/
theorem listColourings_uniform {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V)
    (L : V → Finset C) {d : ℕ} (hd1 : 1 ≤ d) (hL : ∀ v, 2 * d ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 4.71) ^ Fintype.card V ≤
      #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} :=
  LocalLemma.listColourings_of_bound H L
    (fun G hG _ ↦ (Helpers.uniform_count_471 Fintype.card_pos hd1 G hG).le) hL hd

/-- Rainbow matchings: at least `(2 * (D - 1) / 4.71) ^ n`. The multigraph has the set of edges `W`,
at most `D` edges at every vertex and at least `4 * (D - 1)` edges of every colour. -/
theorem rainbowMatchings_uniform {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    (ends : W → Sym2 V) (colour : W → ι) {D : ℕ} (hD2 : 2 ≤ D)
    (hD : ∀ v, #{e | v ∈ ends e} ≤ D) (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (2 * ((D : ℝ) - 1) / 4.71) ^ Fintype.card ι ≤ #{f : ι → W | (∀ i, colour (f i) = i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)} := by
  refine LocalLemma.rainbowMatchings_of_bound ends colour (fun G hG ↦ ?_) hD hc
  refine le_trans (le_of_eq ?_)
    (Helpers.uniform_count_471 Fintype.card_pos (by omega) G hG).le
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  congr 1

/-- The probability of an event for one of several independent values. -/
lemma pi_real_eval {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {s : Set (V j)}
    (hs : MeasurableSet s) : (Measure.pi μ).real {x | x j ∈ s} = (μ j).real s := by
  rw [← (measurePreserving_eval μ j).map_eq, map_measureReal_apply (measurable_pi_apply j) hs]
  rfl

/-- One value is chosen from each of the finite sets `V i`. If for every value the shares of the
values of the other sets in conflict with it have sum at most `1 / 2`, then at least
`∏ i, |V i| / 9.42` choices have no conflict. -/
theorem uniform_choices {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    {C : ∀ i j, V i → V j → Prop} (symm : ∀ i j x y, C i j x y → C j i y x)
    (half : ∀ i x, ∑ j ∈ univ.erase i, (#{y | C i j x y} : ℝ) / Fintype.card (V j) ≤ 1 / 2) :
    ∏ i, (Fintype.card (V i) : ℝ) / 9.42 ≤
      #{x : ∀ i, V i | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
  by_cases hV : ∃ i, Fintype.card (V i) = 0
  · obtain ⟨i, hi⟩ := hV
    rw [prod_eq_zero (mem_univ i) (by rw [hi, Nat.cast_zero, zero_div])]
    exact Nat.cast_nonneg _
  push Not at hV
  have hne (i : ι) : Nonempty (V i) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (hV i))
  let mV (i : ι) : MeasurableSpace (V i) := ⊤
  have dV (i : ι) : DiscreteMeasurableSpace (V i) := ⟨fun _ ↦ trivial⟩
  let μ (i : ι) : Measure (V i) := uniformOn Set.univ
  have hμ (i : ι) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hμs (i : ι) (s : Finset (V i)) : (μ i).real s = #s / Fintype.card (V i) := by
    simp [μ, uniformOn_univ, Measure.real, ENNReal.toReal_div]
  have h1 := local_lemma (P := Measure.pi μ) (X := fun i x ↦ x i) (C := C)
    measurable_pi_apply (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id) symm
    (fun _ _ ↦ .of_discrete) fun i ↦ .of_forall fun x ↦ by
      refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) (half i (x i))
      rw [← hμs j, ← pi_real_eval μ j .of_discrete]
      simp
  have h2 : {x : ∀ i, V i | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} =
      (({x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} : Finset (∀ i, V i)) : Set (∀ i, V i)) := by
    simp
  have h3 (x : ∀ i, V i) : (Measure.pi μ).real {x} = ∏ i, 1 / (Fintype.card (V i) : ℝ) := by
    rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    have := hμs i {x i}
    rwa [coe_singleton, card_singleton, Nat.cast_one] at this
  rw [h2, ← sum_measureReal_singleton, sum_congr rfl fun x _ ↦ h3 x, sum_const, nsmul_eq_mul] at h1
  calc ∏ i, (Fintype.card (V i) : ℝ) / 9.42 =
        (1 / 9.42) ^ Fintype.card ι * ∏ i, (Fintype.card (V i) : ℝ) := by
        rw [prod_congr rfl fun i _ ↦ div_eq_mul_one_div _ _, prod_mul_distrib, prod_const,
          card_univ, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by
        rw [mul_assoc, ← prod_mul_distrib, prod_eq_one, mul_one]
        exact fun i _ ↦ one_div_mul_cancel (Nat.cast_ne_zero.mpr (hV i))

/-- For each colour `a` in the list of a vertex `v`, the numbers `1 / |L w|` have sum at most `1 / 2`
over the neighbours `w` of `v` with `a` in their list. Then there are at least `∏ v, |L v| / 9.42`
proper colourings from the lists. -/
theorem listColourings {V : Type*} [Fintype V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)
    (half : ∀ v, ∀ a ∈ L v, ∑ w with H.Adj v w ∧ a ∈ L w, 1 / (#(L w) : ℝ) ≤ 1 / 2) :
    ∏ v, (#(L v) : ℝ) / 9.42 ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} := by
  have h := uniform_choices (V := fun v ↦ L v) (C := fun v w a b ↦ H.Adj v w ∧ a.1 = b.1)
    (fun _ _ _ _ h ↦ ⟨h.1.symm, h.2.symm⟩) fun v a ↦ by
      refine le_trans ?_ (half v a a.2)
      rw [sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun w _ _ ↦ by positivity).trans
        (sum_le_sum fun w _ ↦ ?_)
      rw [Fintype.card_coe]
      split_ifs with h
      · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        refine Nat.cast_le_one.mpr (card_le_one.mpr fun b hb b' hb' ↦ Subtype.ext ?_)
        simp only [mem_filter, mem_univ, true_and] at hb hb'
        exact hb.2.symm.trans hb'.2
      · rw [card_eq_zero.mpr (eq_empty_of_forall_notMem fun b hb ↦ ?_), Nat.cast_zero, zero_div]
        simp only [mem_filter, mem_univ, true_and] at hb
        exact h ⟨hb.1, hb.2 ▸ b.2⟩
  simp only [Fintype.card_coe] at h
  refine h.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun x v ↦ (x v).1) (fun x hx ↦ ?_)
    fun x _ y _ hxy ↦ funext fun v ↦ Subtype.ext (congrFun hxy v)))
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
  exact mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v ↦ (x v).2,
    fun v w hA he ↦ hx v w hA.ne ⟨hA, he⟩⟩)

end HalfLoad

#print axioms HalfLoad.local_lemma
#print axioms HalfLoad.uniform_choices
#print axioms HalfLoad.listColourings
#print axioms HalfLoad.listColourings_uniform
#print axioms HalfLoad.rainbowMatchings_uniform
