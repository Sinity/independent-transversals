module

public import LocalLemma.Transfer
public import Transversals
public import Transversals.Corollaries
public import Mathlib.Probability.UniformOn

@[expose] public section

/-!
# Independent random variables with conflicts

`ι` is a finite index set of size `n`, the variables `X i` are independent, and `C i j x y` says
that the value `x` of `X i` is in conflict with the value `y` of `X j`. If for almost every value of
`X i` the conflict probabilities sum to at most `1/2`, there is no conflict with probability at
least `(1/40) ^ n`, and at least `2 * (1/2) ^ n` if every single conflict probability is small.
-/

namespace LocalLemma
open MeasureTheory ProbabilityTheory Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical ENNReal

theorem transversalCount_zero (d : ℕ) (G : SimpleGraph (Fin 0 × Fin (2 * d))) :
    transversalCount 0 d G = 1 := by
  unfold transversalCount
  rw [filter_true_of_mem fun f _ i => i.elim0]
  simp

/-- The uniform count. -/
theorem manyTransversals_uniform (n : ℕ) : ManyTransversals n 1 ((1 / 40) ^ n) := by
  intro d hd G hG _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [transversalCount_zero]
  · refine le_trans (le_of_eq ?_) (Transversals.uniform_count hn hd G hG)
    rw [← mul_pow]
    congr 1
    ring

/-- The share `2 ^ (1 - n)` for graphs without dense links between two rows. -/
theorem exists_manyTransversals_two_pow :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, 1 ≤ n → ManyTransversals n δ (2 * (1 / 2) ^ n) := by
  obtain ⟨δ, hδ, h⟩ := Transversals.sparse_count
  refine ⟨δ, hδ, fun n hn d hd G hG hrow => ?_⟩
  refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (h n d hn hd G hG hrow))
  push_cast
  rw [mul_assoc, ← mul_pow]
  congr 2
  ring

section
variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
  {C : ∀ i j, E i → E j → Prop}

/-- The transfer for random variables. -/
theorem prob_ge_of_manyTransversals (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    {δ c : ℝ} (hc : ManyTransversals (Fintype.card ι) δ c) (hδ : 0 < δ)
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2)
    (hone : ∀ i j, j ≠ i → ∀ᵐ ω ∂P, P.real {ω' | C i j (X i ω) (X j ω')} ≤ δ / 2) :
    c ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  let φ := Fintype.equivFin ι
  let μ : ∀ a, Measure (E (φ.symm a)) := fun a => P.map (X (φ.symm a))
  have : ∀ a, IsProbabilityMeasure (μ a) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).mpr inferInstance
  have hsec : ∀ i j (x : E i), MeasurableSet {y | C i j x y} := fun i j x =>
    measurable_prodMk_left (hmeas i j)
  have hprob : ∀ i j (x : E i), (P.map (X j)).real {y | C i j x y} = P.real {ω | C i j x (X j ω)} :=
    fun i j x => map_measureReal_apply (hX j) (hsec i j x)
  have hsecm : ∀ i j, Measurable fun x : E i => (P.map (X j)).real {y | C i j x y} := fun i j => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) (hX j).aemeasurable).mpr inferInstance
    exact (measurable_measure_prodMk_left (ν := P.map (X j)) (hmeas i j)).ennreal_toReal
  have h := transfer (μ := μ) (C := fun a b => C (φ.symm a) (φ.symm b)) (fun _ _ => hC _ _)
    (fun _ _ => hmeas _ _) hc hδ (fun a => ?_) fun a b hab => ?_
  · refine h.trans (le_of_eq ?_)
    have hlaw := (iIndepFun_iff_map_fun_eq_pi_map fun a => (hX (φ.symm a)).aemeasurable).mp
      (hind.precomp φ.symm.injective)
    have hfree : MeasurableSet {x : ∀ a, E (φ.symm a) |
        ∀ a b, a ≠ b → ¬ C (φ.symm a) (φ.symm b) (x a) (x b)} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => .iInter fun _ => ?_
      have hab : Measurable fun x : ∀ a, E (φ.symm a) => (x a, x b) :=
        (measurable_pi_apply a).prodMk (measurable_pi_apply b)
      exact (hab (hmeas _ _)).compl
    rw [← hlaw, map_measureReal_apply (measurable_pi_iff.mpr fun a => hX _) hfree]
    congr 1
    ext ω
    constructor
    · intro h i j hij
      obtain ⟨a, rfl⟩ := φ.symm.surjective i
      obtain ⟨b, rfl⟩ := φ.symm.surjective j
      exact h a b fun hab => hij (hab ▸ rfl)
    · exact fun h a b hab => h _ _ (φ.symm.injective.ne hab)
  · refine (ae_map_iff (hX _).aemeasurable (measurableSet_le
      (Finset.measurable_sum _ fun b _ => hsecm _ _) measurable_const)).mpr ?_
    filter_upwards [hsum (φ.symm a)] with ω hω
    refine le_trans (le_of_eq ?_) hω
    refine sum_bij (fun b _ => φ.symm b) (fun b hb => ?_) (fun _ _ _ _ h => φ.symm.injective h)
      (fun j hj => ⟨φ j, ?_, φ.symm_apply_apply j⟩) fun b _ => hprob _ _ _
    · exact mem_erase.mpr ⟨φ.symm.injective.ne (ne_of_mem_erase hb), mem_univ _⟩
    · refine mem_erase.mpr ⟨fun h => ne_of_mem_erase hj ?_, mem_univ _⟩
      rw [← h, φ.symm_apply_apply]
  · refine (ae_map_iff (hX _).aemeasurable (measurableSet_le (hsecm _ _) measurable_const)).mpr ?_
    filter_upwards [hone _ _ (φ.symm.injective.ne hab)] with ω hω
    exact (hprob _ _ _).trans_le hω

/-- Without a condition on single conflict probabilities. -/
theorem prob_ge_of_manyTransversals_one (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    {c : ℝ} (hc : ManyTransversals (Fintype.card ι) 1 c)
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    c ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  refine prob_ge_of_manyTransversals hX hind hC hmeas hc one_pos hsum fun i j hij => ?_
  filter_upwards [hsum i] with ω hω
  exact (single_le_sum (f := fun j => P.real {ω' | C i j (X i ω) (X j ω')})
    (fun _ _ => measureReal_nonneg) (mem_erase.mpr ⟨hij, mem_univ j⟩)).trans hω

/-- **A local lemma with threshold one half.** -/
theorem local_lemma (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 40 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  prob_ge_of_manyTransversals_one hX hind hC hmeas (manyTransversals_uniform _) hsum

end

/-- **Small conflict probabilities.** There is an absolute `ε > 0` such that the
bound `2 ^ (1 - n)` holds if no conflict with a single variable is more likely than `ε`. -/
theorem exists_local_lemma_two_pow : ∃ ε : ℝ, 0 < ε ∧
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
      {C : ∀ i j, E i → E j → Prop}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i j x y, C i j x y → C j i y x) →
      (∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) →
      (∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) →
      (∀ i j, j ≠ i → ∀ᵐ ω ∂P, P.real {ω' | C i j (X i ω) (X j ω')} ≤ ε) →
      2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} := by
  obtain ⟨δ, hδ, h⟩ := exists_manyTransversals_two_pow
  exact ⟨δ / 2, half_pos hδ, fun hX hind hC hmeas hsum hone =>
    prob_ge_of_manyTransversals hX hind hC hmeas (h _ Fintype.card_pos) hδ hsum hone⟩

/-- **Both forms of the counting problem are equivalent.** For fixed `n`, a share `c` of independent
transversals in all graphs with rows of `2 * d` labels and maximum degree at most `d`, for all `d`,
is the same as a probability `c` of no conflict for all independent values with conflict sums at
most one half. Uniform labels give the converse. -/
theorem share_iff_prob (n : ℕ) (c : ℝ) :
    (∀ d : ℕ, 1 ≤ d → ∀ G : SimpleGraph (Fin n × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      c * (2 * d : ℝ) ^ n ≤ transversalCount n d G) ↔
    ∀ (E : Fin n → Type) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (μ i)] (C : ∀ i j, E i → E j → Prop),
      (∀ i j x y, C i j x y → C j i y x) →
      (∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) →
      (∀ i, ∀ᵐ x ∂μ i, ∑ j ∈ univ.erase i, (μ j).real {y | C i j x y} ≤ 1 / 2) →
      c ≤ (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
  constructor
  · intro h E _ μ _ C hC hmeas hsum
    refine transfer hC hmeas (δ := 1) (fun d hd G hG _ => h d hd G hG) one_pos hsum
      fun i j hij => ?_
    filter_upwards [hsum i] with x hx
    exact (single_le_sum (f := fun j => (μ j).real {y | C i j x y})
      (fun _ _ => measureReal_nonneg) (mem_erase.mpr ⟨hij, mem_univ j⟩)).trans hx
  · intro h d hd G hG
    have hd' : (0 : ℝ) < 2 * d := by positivity
    have : NeZero (2 * d) := ⟨by omega⟩
    let μ : Fin n → Measure (Fin (2 * d)) := fun _ => uniformOn Set.univ
    have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ =>
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have hμs : ∀ i (s : Finset (Fin (2 * d))), (μ i).real s = #s / (2 * d) := fun i s => by
      simp [μ, uniformOn_univ, Measure.real, ENNReal.toReal_div]
    have h1 := h (fun _ => Fin (2 * d)) μ (fun i j x y => i ≠ j ∧ G.Adj (i, x) (j, y))
      (fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ _ => .of_discrete)
      fun i => .of_forall fun x => ?_
    · have h2 : {x : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ (i ≠ j ∧ G.Adj (i, x i) (j, x j))} =
          ({f | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} : Finset (Fin n → Fin (2 * d))) := by
        ext x
        simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and]
        exact forall₂_congr fun i j => ⟨fun h hij hG => h hij ⟨hij, hG⟩, fun h hij hG => h hij hG.2⟩
      have h3 : ∀ x : Fin n → Fin (2 * d), (Measure.pi μ).real {x} = (1 / (2 * d : ℝ)) ^ n := by
        intro x
        rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
        have h4 : ∀ i, (μ i {x i}).toReal = 1 / (2 * d : ℝ) := fun i => by
          simpa [Measure.real] using hμs i {x i}
        simp [h4]
      rw [h2, ← sum_measureReal_singleton, sum_congr rfl fun x _ => h3 x, sum_const, nsmul_eq_mul]
        at h1
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hd'.ne', one_pow, mul_one]
      unfold transversalCount
      rfl
    · have h2 : ∀ j ∈ univ.erase i, (μ j).real {y | i ≠ j ∧ G.Adj (i, x) (j, y)} =
          #{y | G.Adj (i, x) (j, y)} / (2 * d : ℝ) := fun j hj => by
        rw [← hμs j]
        congr 1
        ext y
        simp [(ne_of_mem_erase hj).symm]
      rw [sum_congr rfl h2, ← sum_div, div_le_iff₀ hd']
      have h3 : ∑ j ∈ univ.erase i, #{y | G.Adj (i, x) (j, y)} ≤ d := by
        refine le_trans ?_ (hG (i, x))
        unfold degree
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun q => (q.1, q.2)) (fun q hq => ?_) ?_
        · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_sigma.mp (mem_coe.mp hq)).2).2⟩)
        · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rfl
      have h4 : (∑ j ∈ univ.erase i, (#{y | G.Adj (i, x) (j, y)} : ℝ)) ≤ d := by exact_mod_cast h3
      linarith

end LocalLemma
