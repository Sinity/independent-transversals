module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conflict sums of at most one quarter on average

The variables `X i` are independent, and `C i j x y` says that the value `x` of `X i` is in conflict
with the value `y` of `X j`. Let `conflict C X i j` be the event that `X i` and `X j` are in
conflict, and let its probabilities sum to at most `1 / 4` over `j ≠ i`. If `i` joins a set `S` of
indices, the probability of no conflict falls at most by the factor `1 / 2`.
-/

@[expose] public section

namespace LocalLemmaAverage

open MeasureTheory ProbabilityTheory Finset

variable {ι : Type*} {Ω : Type*} {E : ι → Type*}

/-- The values of `X i` and `X j` are in conflict. -/
def conflict (C : ∀ i j, E i → E j → Prop) (X : ∀ i, Ω → E i) (i j : ι) : Set Ω :=
  {ω | C i j (X i ω) (X j ω)}

/-- The variables with an index in `S` have no conflict among themselves. -/
def free (C : ∀ i j, E i → E j → Prop) (X : ∀ i, Ω → E i) (S : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ C i j (X i ω) (X j ω)}

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i} {C : ∀ i j, E i → E j → Prop}

omit [IsProbabilityMeasure P] in
/-- A conflict of two variables is independent of the conflicts among others. -/
lemma free_inter_conflict [DecidableEq ι] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) {S : Finset ι} {i j : ι}
    (hi : i ∉ S) (hj : j ∉ S) :
    P.real (free C X S ∩ conflict C X i j) = P.real (free C X S) * P.real (conflict C X i j) := by
  let T : Finset ι := {i, j}
  have hiT : i ∈ T := mem_insert_self i _
  have hjT : j ∈ T := mem_insert_of_mem (mem_singleton_self j)
  have hST : Disjoint S T := by
    rw [disjoint_right]
    intro k hk
    obtain rfl | hk := mem_insert.mp hk
    exacts [hi, mem_singleton.mp hk ▸ hj]
  let A : Set (∀ k : S, E k) := {x | ∀ k l : S, (k : ι) ≠ l → ¬ C k l (x k) (x l)}
  let B : Set (∀ k : T, E k) := {x | C i j (x ⟨i, hiT⟩) (x ⟨j, hjT⟩)}
  have meas {T : Finset ι} (k l : T) :
      MeasurableSet {x : ∀ k : T, E k | C k l (x k) (x l)} := by
    have h := measurableSet_preimage ((measurable_pi_apply (X := fun k : T ↦ E k) k).prodMk
      (measurable_pi_apply l)) (hmeas k l)
    exact h
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact .iInter fun k ↦ .iInter fun l ↦ .iInter fun _ ↦ (meas k l).compl
  have hB : MeasurableSet B := meas ⟨i, hiT⟩ ⟨j, hjT⟩
  have h := (hind.indepFun_finset S T hST hX).measure_inter_preimage_eq_mul A B hA hB
  have eA : (fun ω (k : S) ↦ X k ω) ⁻¹' A = free C X S := by
    ext ω
    exact ⟨fun h k hk l hl hkl ↦ h ⟨k, hk⟩ ⟨l, hl⟩ hkl, fun h k l hkl ↦ h k k.2 l l.2 hkl⟩
  have eB : (fun ω (k : T) ↦ X k ω) ⁻¹' B = conflict C X i j := rfl
  rw [eA, eB] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, measureReal_def, measureReal_def]

/-- The step from `S` to `S ∪ {i}`. -/
lemma half_le [Fintype ι] [DecidableEq ι] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∑ j ∈ univ.erase i, P.real (conflict C X i j) ≤ 1 / 4) (S : Finset ι) :
    ∀ i ∉ S, P.real (free C X S) / 2 ≤ P.real (free C X (insert i S)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro i hi
  -- The bad part of `free S` is covered by one event for each `j` in `S`.
  have hcover : free C X S ⊆
      free C X (insert i S) ∪ ⋃ j ∈ S, free C X (S.erase j) ∩ conflict C X i j := by
    intro ω hω
    by_cases h : ∃ j ∈ S, C i j (X i ω) (X j ω)
    · obtain ⟨j, hj, h⟩ := h
      exact .inr (Set.mem_biUnion hj
        ⟨fun k hk l hl ↦ hω k (mem_of_mem_erase hk) l (mem_of_mem_erase hl), h⟩)
    · push Not at h
      refine .inl fun k hk l hl hkl ↦ ?_
      obtain rfl | hk' := mem_insert.mp hk <;> obtain rfl | hl' := mem_insert.mp hl
      exacts [absurd rfl hkl, h l hl', fun hc ↦ h k hk' (hC _ _ _ _ hc), hω k hk' l hl' hkl]
  have h1 := (measureReal_mono (μ := P) hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  have h2 : ∑ j ∈ S, P.real (free C X (S.erase j) ∩ conflict C X i j) ≤
      ∑ j ∈ S, 2 * P.real (free C X S) * P.real (conflict C X i j) := by
    refine sum_le_sum fun j hj ↦ ?_
    rw [free_inter_conflict hX hind hmeas (fun h ↦ hi (mem_of_mem_erase h)) (notMem_erase j S)]
    have h := ih _ (erase_ssubset hj) j (notMem_erase j S)
    rw [insert_erase hj] at h
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  have h3 : ∑ j ∈ S, P.real (conflict C X i j) ≤ 1 / 4 :=
    (sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi, mem_univ j⟩)
      fun _ _ _ ↦ measureReal_nonneg).trans (hsum i)
  rw [← mul_sum] at h2
  have h4 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 2 * P.real (free C X S) by positivity)
  linarith

/-- **The bound** in terms of the probabilities of the conflicts. -/
theorem two_mul_le [Fintype ι] [Nonempty ι] [DecidableEq ι] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∑ j ∈ univ.erase i, P.real (conflict C X i j) ≤ 1 / 4) :
    2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real (free C X univ) := by
  suffices h : ∀ S : Finset ι, S.Nonempty → 2 * (1 / 2 : ℝ) ^ #S ≤ P.real (free C X S) from
    h univ univ_nonempty
  intro S hS
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    have h : free C X {i} = Set.univ := Set.eq_univ_of_forall fun ω k hk l hl hkl ↦
      absurd ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm) hkl
    rw [h, card_singleton, probReal_univ]
    norm_num
  | cons i S hi _ ih =>
    rw [card_cons, cons_eq_insert, pow_succ]
    linarith [half_le hX hind hC hmeas hsum S i hi]

/-- The probability of a conflict is the mean of the load. -/
lemma integral_load (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2}) {i j : ι} (hij : i ≠ j) :
    Integrable (fun ω ↦ P.real {ω' | C i j (X i ω) (X j ω')}) P ∧
      ∫ ω, P.real {ω' | C i j (X i ω) (X j ω')} ∂P = P.real (conflict C X i j) := by
  have : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  let s : Set (E i × E j) := {z | C i j z.1 z.2}
  have hs : MeasurableSet s := hmeas i j
  have e (x : E i) : P.real {ω' | C i j x (X j ω')} = (P.map (X j)).real (Prod.mk x ⁻¹' s) :=
    (map_measureReal_apply (hX j) (measurable_prodMk_left hs)).symm
  have hint := Measure.integrable_measure_prodMk_left (μ := P.map (X i)) (ν := P.map (X j)) hs
    (measure_ne_top _ _)
  simp only [e]
  refine ⟨hint.comp_measurable (hX i), ?_⟩
  rw [← integral_map (hX i).aemeasurable hint.aestronglyMeasurable]
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top _ _), ← Measure.prod_apply hs,
    ← (hind.indepFun hij).map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable,
    Measure.map_apply ((hX i).prodMk (hX j)) hs]
  rfl

end LocalLemmaAverage
