module

public import LocalLemma.Rows
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Random labels without large atoms

Fix a finite conflict graph in which every label has at most `d` conflicts in other rows, and choose
one label of every row independently, no label with probability above `1 / (2 * d)`. The probability
of no conflict is linear in the law of each row, so it is least for a uniform law on `2 * d` labels,
and there it is the share of independent transversals.
-/

namespace LocalLemma
open Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- The mean of `f` under a law with atoms of at most `1 / m` is at least its mean over some set of
`m` elements. -/
theorem exists_card_eq_mean_le {β : Type*} [Fintype β] {m : ℕ} (hm : 0 < m) (w f : β → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (hwm : ∀ x, w x ≤ 1 / m) :
    ∃ S : Finset β, #S = m ∧ ∑ x, (if x ∈ S then 1 / (m : ℝ) else 0) * f x ≤ ∑ x, w x * f x := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : m ≤ Fintype.card β := by
    have h : (1 : ℝ) ≤ Fintype.card β * (1 / m) := by
      calc (1 : ℝ) = ∑ x, w x := hw1.symm
        _ ≤ ∑ _x : β, 1 / (m : ℝ) := sum_le_sum fun x _ => hwm x
        _ = _ := by simp
    rw [mul_one_div, le_div_iff₀ hm', one_mul] at h
    exact_mod_cast h
  -- take a set of `m` elements with the least sum
  obtain ⟨S, hS, hmin⟩ := exists_min_image (powersetCard m (univ : Finset β))
    (fun S => ∑ x ∈ S, f x)
    (powersetCard_nonempty.mpr (by simpa using hcard))
  have hSm : #S = m := (mem_powersetCard.mp hS).2
  have hswap : ∀ x ∈ S, ∀ y ∉ S, f x ≤ f y := fun x hx y hy => by
    have hy' : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
    have h := hmin (insert y (S.erase x)) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hy', card_erase_of_mem hx, hSm]
      omega⟩)
    rw [sum_insert hy', ← add_sum_erase S f hx] at h
    linarith
  obtain ⟨z, hz, hzmax⟩ := exists_max_image S f (card_pos.mp (hSm ▸ hm))
  refine ⟨S, hSm, ?_⟩
  have h1 : ∑ x, (if x ∈ S then 1 / (m : ℝ) else 0) = 1 := by
    rw [sum_ite_mem, univ_inter, sum_const, hSm, nsmul_eq_mul, mul_one_div_cancel hm'.ne']
  have h2 : 0 ≤ ∑ x, (w x - if x ∈ S then 1 / (m : ℝ) else 0) * (f x - f z) := by
    refine sum_nonneg fun x _ => ?_
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hwm x)) (sub_nonpos.mpr (hzmax x hx))
    · rw [ite_eq_right hx, sub_zero]
      exact mul_nonneg (hw0 x) (sub_nonneg.mpr (hswap z hz x hx))
  have h3 : ∑ x, (w x - if x ∈ S then 1 / (m : ℝ) else 0) * (f x - f z) =
      ∑ x, w x * f x - ∑ x, (if x ∈ S then 1 / (m : ℝ) else 0) * f x -
        (∑ x, w x - ∑ x, if x ∈ S then 1 / (m : ℝ) else 0) * f z := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h3, hw1, h1] at h2
  linarith

section
variable {ι : Type*} [Fintype ι] {Λ : ι → Type*} [∀ i, Fintype (Λ i)]

/-- The mean of `I` over independent labels with the weights `w i`. -/
noncomputable def mean (w : ∀ i, Λ i → ℝ) (I : (∀ i, Λ i) → ℝ) : ℝ := ∑ f, (∏ i, w i (f i)) * I f

/-- The mean is linear in the law of one row. -/
theorem exists_mean_update (w : ∀ i, Λ i → ℝ) (I : (∀ i, Λ i) → ℝ) (i : ι) :
    ∃ g : Λ i → ℝ, ∀ a, mean (Function.update w i a) I = ∑ x, a x * g x := by
  refine ⟨fun x => ∑ f with f i = x, (∏ j ∈ univ.erase i, w j (f j)) * I f, fun a => ?_⟩
  unfold mean
  rw [← sum_fiberwise univ (fun f : ∀ i, Λ i => f i)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self, (mem_filter.mp hf).2,
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)], mul_assoc]

/-- The mean is at least the mean over uniform laws on some sets of `m` labels. -/
theorem exists_uniform_mean_le {m : ℕ} (hm : 0 < m) (w : ∀ i, Λ i → ℝ) (I : (∀ i, Λ i) → ℝ)
    (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1) (hwm : ∀ i x, w i x ≤ 1 / m) :
    ∃ S : ∀ i, Finset (Λ i), (∀ i, #(S i) = m) ∧
      mean (fun i x => if x ∈ S i then 1 / (m : ℝ) else 0) I ≤ mean w I := by
  have key : ∀ T : Finset ι, ∃ S : ∀ i, Finset (Λ i), (∀ i, #(S i) = m) ∧
      mean (fun i => if i ∈ T then fun x => if x ∈ S i then 1 / (m : ℝ) else 0 else w i) I ≤
        mean w I := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      choose S hS _ using fun i => exists_card_eq_mean_le hm (w i) 0 (hw0 i) (hw1 i) (hwm i)
      exact ⟨S, hS, by simp⟩
    | insert i T hi ih =>
      obtain ⟨S, hS, hle⟩ := ih
      set v : ∀ i, Λ i → ℝ :=
        fun i => if i ∈ T then fun x => if x ∈ S i then 1 / (m : ℝ) else 0 else w i with hv
      obtain ⟨g, hg⟩ := exists_mean_update v I i
      obtain ⟨A, hA, hAle⟩ := exists_card_eq_mean_le hm (w i) g (hw0 i) (hw1 i) (hwm i)
      refine ⟨Function.update S i A, fun j => ?_, le_trans (le_of_eq ?_) (le_trans
        (a := mean (Function.update v i fun x => if x ∈ A then 1 / (m : ℝ) else 0) I) ?_ hle)⟩
      · by_cases hj : j = i
        · subst hj
          simpa using hA
        · simpa [Function.update_of_ne hj] using hS j
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hv, hj]
      · rw [hg]
        refine hAle.trans (le_of_eq ?_)
        rw [← hg]
        congr 1
        have : v i = w i := by simp [hv, hi]
        rw [← this, Function.update_eq_self]
  obtain ⟨S, hS, h⟩ := key univ
  exact ⟨S, hS, by simpa using h⟩

variable (K : ∀ i j, Λ i → Λ j → Prop)

/-- **Labels without large atoms**, for weights. -/
theorem mean_ge_of_bound (hK : ∀ i j x y, K i j x y → K j i y x) {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      c * (2 * d : ℝ) ^ Fintype.card ι ≤ transversalCount (Fintype.card ι) d G)
    (hdeg : ∀ i x, #{q : Σ j, Λ j | q.1 ≠ i ∧ K i q.1 x q.2} ≤ d)
    (w : ∀ i, Λ i → ℝ) (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hwd : ∀ i x, w i x ≤ 1 / (2 * d)) :
    c ≤ mean w fun f => if ∀ i j, i ≠ j → ¬ K i j (f i) (f j) then 1 else 0 := by
  have hd' : (0 : ℝ) < 2 * d := by positivity
  obtain ⟨S, hS, hle⟩ := exists_uniform_mean_le (m := 2 * d) (by omega) w
    (fun f => if ∀ i j, i ≠ j → ¬ K i j (f i) (f j) then 1 else 0) hw0 hw1
    fun i x => by simpa using hwd i x
  refine le_trans ?_ hle
  have hcount := count_of_rows K hK h S (fun i => (hS i).ge) fun i x _ =>
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg i x)
  have hmean : mean (fun i x => if x ∈ S i then 1 / ((2 * d : ℕ) : ℝ) else 0)
      (fun f => if ∀ i j, i ≠ j → ¬ K i j (f i) (f j) then 1 else 0) =
      (1 / (2 * d : ℝ)) ^ Fintype.card ι *
        #{f ∈ Fintype.piFinset S | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} := by
    unfold mean
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter, ← sum_subset (subset_univ _)]
    · refine sum_congr rfl fun f hf => ?_
      rw [prod_congr rfl fun i _ => ite_eq_left (Fintype.mem_piFinset.mp hf i), prod_const,
        card_univ]
      push_cast
      split <;> simp
    · intro f _ hf
      obtain ⟨i, hi⟩ : ∃ i, f i ∉ S i := by
        by_contra! h
        exact hf (Fintype.mem_piFinset.mpr h)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  rw [hmean]
  calc c = (1 / (2 * d : ℝ)) ^ Fintype.card ι * (c * (2 * d : ℝ) ^ Fintype.card ι) := by
        rw [mul_left_comm, ← mul_pow, one_div_mul_cancel hd'.ne', one_pow, mul_one]
    _ ≤ _ := by gcongr

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [∀ i, MeasurableSpace (Λ i)] [∀ i, MeasurableSingletonClass (Λ i)] {X : ∀ i, Ω → Λ i}

/-- **Labels without large atoms.** Independent random labels, none with probability above
`1 / (2 * d)`, avoid all conflicts with probability at least `c` if every graph of maximum degree at
most `d` with rows of `2 * d` labels has at least the share `c` of independent transversals. -/
theorem prob_ge_of_atoms (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hK : ∀ i j x y, K i j x y → K j i y x) {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      c * (2 * d : ℝ) ^ Fintype.card ι ≤ transversalCount (Fintype.card ι) d G)
    (hdeg : ∀ i x, #{q : Σ j, Λ j | q.1 ≠ i ∧ K i q.1 x q.2} ≤ d)
    (hatom : ∀ i x, P.real {ω | X i ω = x} ≤ 1 / (2 * d)) :
    c ≤ P.real {ω | ∀ i j, i ≠ j → ¬ K i j (X i ω) (X j ω)} := by
  have hμ : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have hatom' : ∀ i x, (P.map (X i)).real {x} = P.real {ω | X i ω = x} := fun i x =>
    map_measureReal_apply (hX i) (measurableSet_singleton x)
  refine (mean_ge_of_bound K hK hd h hdeg (fun i x => P.real {ω | X i ω = x})
    (fun _ _ => measureReal_nonneg) (fun i => ?_) hatom).trans (le_of_eq ?_)
  · simp only [← hatom']
    rw [sum_measureReal_singleton, coe_univ, probReal_univ]
  · have hlaw := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).mp hind
    have hset : ({f | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} : Set (∀ i, Λ i)) =
        (({f | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} : Finset (∀ i, Λ i)) : Set (∀ i, Λ i)) := by
      simp
    have h1 : P.real {ω | ∀ i j, i ≠ j → ¬ K i j (X i ω) (X j ω)} =
        (Measure.pi fun i => P.map (X i)).real {f | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} := by
      rw [← hlaw, map_measureReal_apply (measurable_pi_iff.mpr hX) (Set.toFinite _).measurableSet]
      rfl
    rw [h1, hset, ← sum_measureReal_singleton, sum_filter]
    unfold mean
    refine sum_congr rfl fun f _ => ?_
    have h2 : (Measure.pi fun i => P.map (X i)).real {f} = ∏ i, P.real {ω | X i ω = f i} := by
      rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      exact prod_congr rfl fun i _ => hatom' i (f i)
    rw [h2]
    by_cases hf : ∀ i j, i ≠ j → ¬ K i j (f i) (f j)
    · simp only [ite_eq_left hf, mul_one]
    · simp only [ite_eq_right hf, mul_zero]

end
end LocalLemma
