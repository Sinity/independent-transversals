module

public import ConstantTwenty

/-!
# The local lemma for uniform labels

`uniform_choices`: one label is chosen from each of finitely many finite sets. If the loads for
uniform labels are at most `1 / 2`, then at least `∏ i, |V i| / 20` choices have no conflict.
`listColourings`: the same for the proper colourings from lists of any sizes.
-/

@[expose] public section

namespace UniformChoices

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

/-- The probability of an event for one of several independent values. -/
lemma pi_real_eval {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {s : Set (V j)}
    (hs : MeasurableSet s) : (Measure.pi μ).real {x | x j ∈ s} = (μ j).real s := by
  rw [← (measurePreserving_eval μ j).map_eq, map_measureReal_apply (measurable_pi_apply j) hs]
  rfl

/-- **Uniform labels.** -/
theorem uniform_choices {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    {C : ∀ i j, V i → V j → Prop} (symm : ∀ i j x y, C i j x y → C j i y x)
    (half : ∀ i x, ∑ j ∈ univ.erase i, (#{y | C i j x y} : ℝ) / Fintype.card (V j) ≤ 1 / 2) :
    ∏ i, (Fintype.card (V i) : ℝ) / 20 ≤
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
  have h1 := LocalLemma.local_lemma_twenty (P := Measure.pi μ) (X := fun i x ↦ x i) (C := C)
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
  calc ∏ i, (Fintype.card (V i) : ℝ) / 20 =
        (1 / 20) ^ Fintype.card ι * ∏ i, (Fintype.card (V i) : ℝ) := by
        rw [prod_congr rfl fun i _ ↦ div_eq_mul_one_div _ _, prod_mul_distrib, prod_const,
          card_univ, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by
        rw [mul_assoc, ← prod_mul_distrib, prod_eq_one, mul_one]
        exact fun i _ ↦ one_div_mul_cancel (Nat.cast_ne_zero.mpr (hV i))

/-- **List colourings** with lists of any sizes. -/
theorem listColourings {V : Type*} [Fintype V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)
    (half : ∀ v, ∀ a ∈ L v, ∑ w with H.Adj v w ∧ a ∈ L w, 1 / (#(L w) : ℝ) ≤ 1 / 2) :
    ∏ v, (#(L v) : ℝ) / 20 ≤ #{f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w} := by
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

end UniformChoices
