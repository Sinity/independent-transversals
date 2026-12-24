module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Independent samples and their conflicts

For independent coordinates `u q`, the number of indices `q ∈ S` whose coordinate falls into a
prescribed set is unlikely to exceed its mean by much (Chebyshev). The same holds if the sets depend
on a further coordinate `u p` with `p ∉ S`.
-/

namespace LocalLemma
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

variable {κ : Type*} {F : κ → Type*}

theorem card_filter_eq_sum (S : Finset κ) (A : ∀ q, Set (F q)) (u : ∀ q, F q) :
    (#{q ∈ S | u q ∈ A q} : ℝ) = ∑ q ∈ S, (A q).indicator (1 : F q → ℝ) (u q) := by
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun q _ => by simp [Set.indicator_apply]

variable [∀ q, MeasurableSpace (F q)]

theorem measurable_replace (p : κ) :
    Measurable fun z : F p × (∀ q, F q) => Function.update z.2 p z.1 := by
  refine measurable_pi_iff.mpr fun q => ?_
  by_cases h : q = p
  · subst h
    simpa using measurable_fst
  · simpa [Function.update_of_ne h] using measurable_pi_iff.mp measurable_snd q

variable [Fintype κ] (ν : ∀ q, Measure (F q)) [∀ q, IsProbabilityMeasure (ν q)]

/-- Replacing one coordinate by an independent copy does not change the product law. -/
theorem map_update (p : κ) :
    ((ν p).prod (Measure.pi ν)).map (fun z => Function.update z.2 p z.1) = Measure.pi ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun z : F p × (∀ q, F q) => Function.update z.2 p z.1) ⁻¹' Set.univ.pi s =
      s p ×ˢ Set.univ.pi (Function.update s p Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h p, fun q => ?_⟩
      by_cases hq : q = p
      · subst hq; simp
      · simpa [Function.update_of_ne hq] using h q
    · rintro ⟨h1, h2⟩ q
      by_cases hq : q = p
      · subst hq; simpa using h1
      · simpa [Function.update_of_ne hq] using h2 q
  rw [Measure.map_apply (measurable_replace p) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi,
    ← mul_prod_erase univ (fun q => ν q (Function.update s p Set.univ q)) (mem_univ p),
    ← mul_prod_erase univ (fun q => ν q (s q)) (mem_univ p)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun q hq => by rw [Function.update_of_ne (ne_of_mem_erase hq)]

/-- Chebyshev's inequality for the number of coordinates in prescribed sets. -/
theorem tail_fixed (S : Finset κ) (A : ∀ q, Set (F q)) (hA : ∀ q, MeasurableSet (A q)) {a g : ℝ}
    (hg : 0 < g) (hmean : ∑ q ∈ S, (ν q).real (A q) + g ≤ a) :
    Measure.pi ν {u | a < (#{q ∈ S | u q ∈ A q} : ℝ)} ≤ ENNReal.ofReal (#S / g ^ 2) := by
  let X : κ → (∀ q, F q) → ℝ := fun q u => (A q).indicator (1 : F q → ℝ) (u q)
  have hind : ∀ q, Measurable ((A q).indicator (1 : F q → ℝ)) := fun q =>
    measurable_one.indicator (hA q)
  have hX : ∀ q, Measurable (X q) := fun q => (hind q).comp (measurable_pi_apply q)
  have hb : ∀ q u, X q u ∈ Set.Icc (0 : ℝ) 1 := fun q u => by
    by_cases h : u q ∈ A q <;> simp [X, Set.indicator_apply, h]
  have hL : ∀ q, MemLp (X q) 2 (Measure.pi ν) := fun q =>
    memLp_of_bounded (.of_forall (hb q)) (hX q).aestronglyMeasurable 2
  have hI : ∀ q, ∫ u, X q u ∂Measure.pi ν = (ν q).real (A q) := fun q => by
    have h := (measurePreserving_eval ν q).map_eq
    rw [← integral_indicator_one (hA q), ← h,
      integral_map (measurable_pi_apply q).aemeasurable (hind q).aestronglyMeasurable]
  have hindep : iIndepFun X (Measure.pi ν) := iIndepFun_pi fun q => (hind q).aemeasurable
  have hvar : variance (∑ q ∈ S, X q) (Measure.pi ν) ≤ #S := by
    rw [IndepFun.variance_sum (fun q _ => hL q) fun q _ r _ hqr => hindep.indepFun hqr]
    calc _ ≤ ∑ q ∈ S, (1 : ℝ) := sum_le_sum fun q _ =>
            (variance_le_sq_of_bounded (.of_forall (hb q)) (hX q).aemeasurable).trans (by norm_num)
      _ = #S := by simp
  have hsum : ∫ u, (∑ q ∈ S, X q) u ∂Measure.pi ν = ∑ q ∈ S, (ν q).real (A q) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun q _ => (hL q).integrable one_le_two]
    exact sum_congr rfl fun q _ => hI q
  refine (measure_mono fun u hu => ?_).trans
    ((meas_ge_le_variance_div_sq (memLp_finsetSum' S fun q _ => hL q) hg).trans
      (ENNReal.ofReal_le_ofReal (by gcongr)))
  have hu' : a < ∑ q ∈ S, X q u := by
    have h : a < (#{q ∈ S | u q ∈ A q} : ℝ) := hu
    rwa [card_filter_eq_sum] at h
  change g ≤ |(∑ q ∈ S, X q) u - ∫ u, (∑ q ∈ S, X q) u ∂Measure.pi ν|
  rw [hsum, Finset.sum_apply]
  exact le_trans (by linarith) (le_abs_self _)

/-- The same bound if the sets depend on another coordinate. -/
theorem tail (p : κ) (S : Finset κ) (hp : p ∉ S) (A : ∀ q, F p → Set (F q))
    (hA : ∀ q, MeasurableSet {z : F p × F q | z.2 ∈ A q z.1}) {a g : ℝ} (hg : 0 < g)
    (hmean : ∀ᵐ x ∂ν p, ∑ q ∈ S, (ν q).real (A q x) + g ≤ a) :
    (Measure.pi ν).real {u | a < (#{q ∈ S | u q ∈ A q (u p)} : ℝ)} ≤ #S / g ^ 2 := by
  have hcoord : ∀ q, MeasurableSet {u : ∀ q, F q | u q ∈ A q (u p)} := fun q =>
    ((measurable_pi_apply p).prodMk (measurable_pi_apply q)) (hA q)
  have hB : MeasurableSet {u : ∀ q, F q | a < (#{q ∈ S | u q ∈ A q (u p)} : ℝ)} := by
    have h : Measurable fun u : ∀ q, F q => (#{q ∈ S | u q ∈ A q (u p)} : ℝ) := by
      have h1 : (fun u : ∀ q, F q => (#{q ∈ S | u q ∈ A q (u p)} : ℝ)) = fun u =>
          ∑ q ∈ S, {u : ∀ q, F q | u q ∈ A q (u p)}.indicator (1 : (∀ q, F q) → ℝ) u := by
        funext u
        rw [card_filter, Nat.cast_sum]
        exact sum_congr rfl fun q _ => by simp [Set.indicator_apply]
      rw [h1]
      exact Finset.measurable_sum _ fun q _ => measurable_one.indicator (hcoord q)
    exact measurableSet_lt measurable_const h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  conv_lhs => rw [← map_update ν p]
  rw [Measure.map_apply (measurable_replace p) hB,
    Measure.prod_apply (measurable_replace p hB)]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (#S / g ^ 2))
    (hmean.mono fun x hx => ?_)).trans (by simp)
  have hAx : ∀ q, MeasurableSet (A q x) := fun q => measurable_prodMk_left (hA q)
  refine le_trans (measure_mono fun u hu => ?_) (tail_fixed ν S (fun q => A q x) hAx hg hx)
  have h : a < (#{q ∈ S | Function.update u p x q ∈ A q (Function.update u p x p)} : ℝ) := hu
  have he : {q ∈ S | Function.update u p x q ∈ A q (Function.update u p x p)} =
      {q ∈ S | u q ∈ A q x} := filter_congr fun q hq => by
    rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hq hp)]
  rwa [he] at h

/-- Coordinates at different indices have the joint law of independent variables. -/
theorem map_precomp {ι : Type*} [Fintype ι] (s : ι → κ) (hs : Function.Injective s) :
    (Measure.pi ν).map (fun u i => u (s i)) = Measure.pi fun i => ν (s i) := by
  have h := (iIndepFun_pi (μ := ν) (X := fun _ x => x) fun _ => aemeasurable_id).precomp hs
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (s i)).aemeasurable] at h
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval ν (s i)).map_eq

end LocalLemma
