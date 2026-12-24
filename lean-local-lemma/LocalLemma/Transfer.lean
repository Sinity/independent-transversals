module

public import LocalLemma.Sampling
public import Catalogue
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# From counting independent transversals to avoiding conflicts

Let `μ i` be probability measures and let some pairs of values be in conflict. Fill `M` of the `2d`
positions of row `i` with independent samples of `μ i` and leave the others without conflicts. If
the conflict probabilities at a value sum to at most `1/2`, a sample has at most `M/2` conflicts on
average, less than `d`. We delete the edges at the few samples with more than `d` conflicts and
count the independent transversals of the remaining graph. A fixed transversal consists of
independent values with the laws `μ i`, unless it uses an empty position or a sample with too many
conflicts.
-/

namespace LocalLemma
open MeasureTheory ProbabilityTheory Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical ENNReal

/-- Every graph on `n` rows of `2d` labels with maximum degree at most `d`, and at most `δ d`
neighbours of a label in any other row, has at least `c (2d)^n` independent transversals. -/
def ManyTransversals (n : ℕ) (δ c : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ G : SimpleGraph (Fin n × Fin (2 * d)), (∀ v, degree G v ≤ d) →
    (∀ v (j : Fin n), j ≠ v.1 → (#{x : Fin (2 * d) | G.Adj v (j, x)} : ℝ) ≤ δ * d) →
    c * (2 * d : ℝ) ^ n ≤ transversalCount n d G

/-- Summing a function of one coordinate over all functions. -/
theorem sum_apply_mul_card {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (i : ι) (g : β → ℝ) :
    (∑ f : ι → β, g (f i)) * Fintype.card β = (Fintype.card β : ℝ) ^ Fintype.card ι * ∑ x, g x := by
  have h1 : ∑ f : ι → β, g (f i) = Fintype.card ({j // j ≠ i} → β) * ∑ x, g x := by
    rw [← (Equiv.funSplitAt i β).symm.sum_comp, Fintype.sum_prod_type]
    simp [mul_sum, Equiv.funSplitAt, Equiv.piSplitAt]
  have h2 : (Fintype.card β : ℝ) ^ Fintype.card ι =
      Fintype.card β * Fintype.card ({j // j ≠ i} → β) := by
    rw [← Nat.cast_pow, ← Fintype.card_fun, Fintype.card_congr (Equiv.funSplitAt i β),
      Fintype.card_prod, Nat.cast_mul]
  rw [h1, h2]
  ring

section
variable {n : ℕ} {E : Fin n → Type*} (C : ∀ i j, E i → E j → Prop)

/-- The samples in filled positions of other rows that are in conflict with sample `p`. -/
noncomputable def conflicts {d : ℕ} (M : ℕ) (u : ∀ p : Fin n × Fin (2 * d), E p.1)
    (p : Fin n × Fin (2 * d)) : Finset (Fin n × Fin (2 * d)) :=
  {q ∈ ({q | q.1 ≠ p.1 ∧ q.2 < M} : Finset (Fin n × Fin (2 * d))) | C p.1 q.1 (u p) (u q)}

/-- The conflicts of sample `p` in row `j`. -/
noncomputable def rowConflicts {d : ℕ} (M : ℕ) (u : ∀ p : Fin n × Fin (2 * d), E p.1)
    (p : Fin n × Fin (2 * d)) (j : Fin n) : Finset (Fin n × Fin (2 * d)) :=
  {q ∈ ({q | q.1 = j ∧ q.2 < M} : Finset (Fin n × Fin (2 * d))) | C p.1 q.1 (u p) (u q)}

/-- Position `p` is filled and its sample has few conflicts. -/
def Fine {d : ℕ} (M : ℕ) (δ : ℝ) (u : ∀ p : Fin n × Fin (2 * d), E p.1)
    (p : Fin n × Fin (2 * d)) : Prop :=
  p.2 < M ∧ (#(conflicts C M u p) : ℝ) ≤ d ∧
    ∀ j, j ≠ p.1 → (#(rowConflicts C M u p j) : ℝ) ≤ δ * d

/-- The conflicts between fine samples. -/
def sampleGraph (hC : ∀ i j x y, C i j x y → C j i y x) {d : ℕ} (M : ℕ) (δ : ℝ)
    (u : ∀ p : Fin n × Fin (2 * d), E p.1) : SimpleGraph (Fin n × Fin (2 * d)) where
  Adj p q := p.1 ≠ q.1 ∧ Fine C M δ u p ∧ Fine C M δ u q ∧ C p.1 q.1 (u p) (u q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, hC _ _ _ _ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {C}

/-- The counting step: every independent transversal of the sample graph is free of conflicts or
uses a position that is not fine. -/
theorem count_le (hC : ∀ i j x y, C i j x y → C j i y x) {δ c : ℝ} (hc : ManyTransversals n δ c)
    {d : ℕ} (hd : 1 ≤ d) (hδ : 0 ≤ δ) (M : ℕ) (u : ∀ p : Fin n × Fin (2 * d), E p.1) :
    c * (2 * d : ℝ) ^ n ≤ ∑ f : Fin n → Fin (2 * d),
      ((if ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j)) then 1 else 0) +
        ∑ i, if Fine C M δ u (i, f i) then 0 else 1 : ℝ) := by
  have hdeg : ∀ v, degree (sampleGraph C hC M δ u) v ≤ d := fun v => by
    unfold degree
    by_cases hv : Fine C M δ u v
    · refine le_trans (card_le_card fun q hq => ?_) (Nat.cast_le.mp hv.2.1)
      have h : (sampleGraph C hC M δ u).Adj v q := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.1.symm, h.2.2.1.1⟩, h.2.2.2⟩
    · rw [filter_false_of_mem fun q _ (h : (sampleGraph C hC M δ u).Adj v q) => hv h.2.1]
      simp
  have hrow : ∀ v (j : Fin n), j ≠ v.1 →
      (#{x : Fin (2 * d) | (sampleGraph C hC M δ u).Adj v (j, x)} : ℝ) ≤ δ * d := fun v j hj => by
    by_cases hv : Fine C M δ u v
    · refine le_trans (Nat.cast_le.mpr ?_) (hv.2.2 j hj)
      refine card_le_card_of_injOn (fun x => (j, x)) (fun x hx => ?_)
        fun x _ y _ h => (Prod.mk.inj h).2
      have h : (sampleGraph C hC M δ u).Adj v (j, x) := (mem_filter.mp (mem_coe.mp hx)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, h.2.2.1.1⟩, h.2.2.2⟩)
    · rw [filter_false_of_mem fun x _ (h : (sampleGraph C hC M δ u).Adj v (j, x)) => hv h.2.1]
      simp only [card_empty, Nat.cast_zero]
      positivity
  refine (hc d hd _ hdeg hrow).trans ?_
  unfold transversalCount
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun f _ => ?_
  have h0 : ∀ i, (0 : ℝ) ≤ if Fine C M δ u (i, f i) then 0 else 1 := fun i => by
    split <;> norm_num
  by_cases hf : ∀ i, Fine C M δ u (i, f i)
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ => h0 i)
    by_cases h : ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))
    · rw [ite_eq_left h]
      split <;> norm_num
    · rw [ite_eq_right h,
        ite_eq_right fun h' => h fun i j hij hCij => h' i j hij ⟨hij, hf i, hf j, hCij⟩]
      simp
  · push Not at hf
    obtain ⟨i, hi⟩ := hf
    have h1 := single_le_sum (f := fun i => if Fine C M δ u (i, f i) then (0 : ℝ) else 1)
      (fun i _ => h0 i) (mem_univ i)
    rw [ite_eq_right hi] at h1
    refine le_add_of_nonneg_of_le (by split <;> norm_num) (le_trans ?_ h1)
    split <;> norm_num

variable [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- A filled position is rarely not fine. -/
theorem measureReal_not_fine_le (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    {δ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ i, ∀ᵐ x ∂μ i, ∑ j ∈ univ.erase i, (μ j).real {y | C i j x y} ≤ 1 / 2)
    (hone : ∀ i j, j ≠ i → ∀ᵐ x ∂μ i, (μ j).real {y | C i j x y} ≤ δ / 2)
    {d M : ℕ} {g : ℝ} (hg : 0 < g) (hM : (M : ℝ) / 2 + g ≤ d) (p : Fin n × Fin (2 * d))
    (hp : p.2 < M) :
    (Measure.pi fun q : Fin n × Fin (2 * d) => μ q.1).real {u | ¬ Fine C M δ u p} ≤
      n * (2 * d) / g ^ 2 + n * (n * (2 * d) / (δ * g) ^ 2) := by
  have hcard : ∀ S : Finset (Fin n × Fin (2 * d)), (#S : ℝ) ≤ n * (2 * d) := fun S => by
    have h := card_le_univ S
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  have hfill : (#{k : Fin (2 * d) | (k : ℕ) < M} : ℝ) ≤ M := by
    refine Nat.cast_le.mpr ?_
    calc #{k : Fin (2 * d) | (k : ℕ) < M} ≤ #(range M) := card_le_card_of_injOn (fun k => (k : ℕ))
          (fun k hk => by simpa using hk) fun a _ b _ h => Fin.ext h
      _ = M := card_range M
  have hrowsum : ∀ (j : Fin n) (t : Fin n → ℝ), 0 ≤ t j →
      ∑ q ∈ ({q | q.1 = j ∧ q.2 < M} : Finset (Fin n × Fin (2 * d))), t q.1 ≤ M * t j := by
    intro j t ht
    have h : ({q | q.1 = j ∧ q.2 < M} : Finset (Fin n × Fin (2 * d))) =
        {j} ×ˢ ({k | (k : ℕ) < M} : Finset (Fin (2 * d))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    rw [h, sum_product]
    simp only [sum_singleton, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hfill ht
  have hsub : {u : ∀ q : Fin n × Fin (2 * d), E q.1 | ¬ Fine C M δ u p} ⊆
      {u | (d : ℝ) < #(conflicts C M u p)} ∪
        ⋃ j ∈ univ.erase p.1, {u | δ * d < (#(rowConflicts C M u p j) : ℝ)} := by
    intro u hu
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_lt,
      mem_erase, mem_univ, and_true] at h
    exact hu ⟨hp, h.1, fun j hj => h.2 j hj⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (tail (fun q : Fin n × Fin (2 * d) => μ q.1) p {q | q.1 ≠ p.1 ∧ q.2 < M} (by simp)
      (fun q x => {y | C p.1 q.1 x y}) (fun q => hmeas _ _) hg ?_).trans (by gcongr; exact hcard _)
    filter_upwards [hsum p.1] with x hx
    have h1 : ∑ q ∈ ({q | q.1 ≠ p.1 ∧ q.2 < M} : Finset (Fin n × Fin (2 * d))),
        (μ q.1).real {y | C p.1 q.1 x y} ≤
        ∑ j ∈ univ.erase p.1, M * (μ j).real {y | C p.1 j x y} := by
      rw [← sum_fiberwise_of_maps_to (t := univ.erase p.1) (g := Prod.fst) fun q hq =>
        mem_erase.mpr ⟨(mem_filter.mp hq).2.1, mem_univ _⟩]
      refine sum_le_sum fun j hj => le_trans (le_of_eq ?_)
        (hrowsum j (fun j => (μ j).real {y | C p.1 j x y}) measureReal_nonneg)
      refine sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨h2 ▸ ne_of_mem_erase hj, h3⟩, h2⟩
    rw [← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) M)
    linarith
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j hj => ?_).trans
      (b := #(univ.erase p.1) • (n * (2 * d) / (δ * g) ^ 2 : ℝ)) ?_)
    · refine (tail (fun q : Fin n × Fin (2 * d) => μ q.1) p {q | q.1 = j ∧ q.2 < M}
        (by simp [(ne_of_mem_erase hj).symm]) (fun q x => {y | C p.1 q.1 x y}) (fun q => hmeas _ _)
        (mul_pos hδ hg) ?_).trans (by gcongr; exact hcard _)
      filter_upwards [hone p.1 j (ne_of_mem_erase hj)] with x hx
      have h1 := hrowsum j (fun j => (μ j).real {y | C p.1 j x y}) measureReal_nonneg
      have h2 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) M)
      have h3 := mul_le_mul_of_nonneg_left hM hδ.le
      linarith
    · rw [nsmul_eq_mul]
      have h : #(univ.erase p.1) ≤ n := (card_le_univ _).trans (Fintype.card_fin n).le
      gcongr

/-- The transfer for a fixed number of positions. -/
theorem transfer_step (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    {δ c : ℝ} (hc : ManyTransversals n δ c) (hδ : 0 < δ)
    (hsum : ∀ i, ∀ᵐ x ∂μ i, ∑ j ∈ univ.erase i, (μ j).real {y | C i j x y} ≤ 1 / 2)
    (hone : ∀ i j, j ≠ i → ∀ᵐ x ∂μ i, (μ j).real {y | C i j x y} ≤ δ / 2)
    {d M K : ℕ} (hd : 1 ≤ d) (hK : 0 < K) (hMK : M + 2 * K = 2 * d) :
    c ≤ (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} +
      n * (K / d + (n * (2 * d) / (K : ℝ) ^ 2 + n * (n * (2 * d) / (δ * K) ^ 2))) := by
  set ν := Measure.pi fun q : Fin n × Fin (2 * d) => μ q.1 with hν
  set η : ℝ := n * (2 * d) / (K : ℝ) ^ 2 + n * (n * (2 * d) / (δ * K) ^ 2) with hη
  set P : ℝ := (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} with hP
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη0 : 0 ≤ η := by positivity
  have hMK' : (M : ℝ) + 2 * K = 2 * d := by exact_mod_cast hMK
  have hfree : MeasurableSet {x : ∀ i, E i | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hmeas i j)).compl
  have hcount : ∀ (p : Fin n × Fin (2 * d)) (S : Finset (Fin n × Fin (2 * d))), Measurable
      fun u : ∀ q : Fin n × Fin (2 * d), E q.1 => (#{q ∈ S | C p.1 q.1 (u p) (u q)} : ℝ) := by
    intro p S
    simp only [card_filter, Nat.cast_sum]
    refine Finset.measurable_sum _ fun q _ => ?_
    refine measurable_from_top.comp (Measurable.ite ?_ measurable_const measurable_const)
    have h : Measurable fun u : ∀ q : Fin n × Fin (2 * d), E q.1 =>
        ((u p, u q) : E p.1 × E q.1) := (measurable_pi_apply p).prodMk (measurable_pi_apply q)
    exact h (hmeas p.1 q.1)
  have hfine : ∀ p : Fin n × Fin (2 * d), MeasurableSet
      {u : ∀ q : Fin n × Fin (2 * d), E q.1 | Fine C M δ u p} := by
    intro p
    change MeasurableSet ({_u | (p.2 : ℕ) < M} ∩ ({u | (#(conflicts C M u p) : ℝ) ≤ d} ∩
      {u | ∀ j, j ≠ p.1 → (#(rowConflicts C M u p j) : ℝ) ≤ δ * d}))
    refine (MeasurableSet.const _).inter ((measurableSet_le (hcount p _) measurable_const).inter ?_)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hcount p _) measurable_const
  have hchoice : ∀ f : Fin n → Fin (2 * d), Measurable
      fun (u : ∀ q : Fin n × Fin (2 * d), E q.1) (i : Fin n) => u (i, f i) :=
    fun f => measurable_pi_iff.mpr fun i => measurable_pi_apply (i, f i)
  have hfree' : ∀ f : Fin n → Fin (2 * d), MeasurableSet
      {u : ∀ q : Fin n × Fin (2 * d), E q.1 | ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))} :=
    fun f => hchoice f hfree
  have hlaw : ∀ f : Fin n → Fin (2 * d),
      ν.real {u | ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))} = P := by
    intro f
    have h := map_precomp (fun q : Fin n × Fin (2 * d) => μ q.1) (fun i => (i, f i))
      fun i j h => (Prod.mk.inj h).1
    rw [hP, ← h, map_measureReal_apply (hchoice f) hfree]
    rfl
  have hbad : ∀ p : Fin n × Fin (2 * d),
      ν.real {u | ¬ Fine C M δ u p} ≤ (if (p.2 : ℕ) < M then 0 else 1) + η := by
    intro p
    split_ifs with h
    · rw [zero_add]
      exact measureReal_not_fine_le hmeas hδ hsum hone hK' (by linarith) p h
    · exact measureReal_le_one.trans (by linarith)
  have hint : ∀ s : Set (∀ q : Fin n × Fin (2 * d), E q.1), MeasurableSet s →
      Integrable (s.indicator fun _ => (1 : ℝ)) ν := fun s hs =>
    (integrable_const (1 : ℝ)).indicator hs
  have hval : ∀ s : Set (∀ q : Fin n × Fin (2 * d), E q.1), MeasurableSet s →
      ∫ u, s.indicator (fun _ => (1 : ℝ)) u ∂ν = ν.real s := fun s hs => by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  have hmain : c * (2 * d : ℝ) ^ n ≤ ∑ f : Fin n → Fin (2 * d),
      (P + ∑ i, ((if (f i : ℕ) < M then 0 else 1) + η)) := by
    have h1 : ∀ u, c * (2 * d : ℝ) ^ n ≤ ∑ f : Fin n → Fin (2 * d),
        ({u | ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))}.indicator (fun _ => (1 : ℝ)) u +
          ∑ i, {u | ¬ Fine C M δ u (i, f i)}.indicator (fun _ => (1 : ℝ)) u) := fun u => by
      refine (count_le hC hc hd hδ.le M u).trans (le_of_eq ?_)
      simp [Set.indicator_apply, ite_not]
    have hi1 : ∀ f : Fin n → Fin (2 * d), Integrable
        ({u | ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))}.indicator fun _ => (1 : ℝ)) ν :=
      fun f => hint _ (hfree' f)
    have hi2 : ∀ (f : Fin n → Fin (2 * d)) (i : Fin n), Integrable
        ({u | ¬ Fine C M δ u (i, f i)}.indicator fun _ => (1 : ℝ)) ν := fun f i =>
      hint _ (hfine _).compl
    have hsplit : ∀ f : Fin n → Fin (2 * d), ∫ u,
        ({u | ∀ i j, i ≠ j → ¬ C i j (u (i, f i)) (u (j, f j))}.indicator (fun _ => (1 : ℝ)) u +
          ∑ i, {u | ¬ Fine C M δ u (i, f i)}.indicator (fun _ => (1 : ℝ)) u) ∂ν =
        P + ∑ i, ν.real {u | ¬ Fine C M δ u (i, f i)} := fun f => by
      rw [integral_add (hi1 f) (integrable_finsetSum univ fun i _ => hi2 f i),
        integral_finsetSum univ fun i _ => hi2 f i, hval _ (hfree' f), hlaw f]
      congr 1
      exact sum_congr rfl fun i _ => hval _ (hfine _).compl
    calc c * (2 * d : ℝ) ^ n = ∫ _u, c * (2 * d : ℝ) ^ n ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_finsetSum _ fun f _ =>
          (hi1 f).add (integrable_finsetSum _ fun i _ => hi2 f i)) h1
      _ = ∑ f : Fin n → Fin (2 * d), (P + ∑ i, ν.real {u | ¬ Fine C M δ u (i, f i)}) := by
          rw [integral_finsetSum _ fun f _ =>
            (hi1 f).add (integrable_finsetSum _ fun i _ => hi2 f i)]
          exact sum_congr rfl fun f _ => hsplit f
      _ ≤ _ := sum_le_sum fun f _ => by gcongr with i; exact hbad (i, f i)
  have hempty :
      ∑ k : Fin (2 * d), ((if (k : ℕ) < M then 0 else 1) + η : ℝ) = 2 * K + 2 * d * η := by
    rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k < M then (0 : ℝ) else 1),
      ← hMK, sum_range_add, sum_eq_zero fun k hk => ite_eq_left (mem_range.mp hk)]
    simp [← hMK']
  have hpow : (0 : ℝ) < (2 * d : ℝ) ^ n := by positivity
  have hone' : ∀ i : Fin n, ∑ f : Fin n → Fin (2 * d), ((if (f i : ℕ) < M then 0 else 1) + η : ℝ) =
      (2 * d : ℝ) ^ n * (K / d + η) := by
    intro i
    have h := sum_apply_mul_card i fun k : Fin (2 * d) => ((if (k : ℕ) < M then 0 else 1) + η : ℝ)
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [hempty] at h
    have h' : (K : ℝ) / d * (2 * d) = 2 * K := by field_simp
    refine mul_right_cancel₀ (show (2 * d : ℝ) ≠ 0 by positivity) (h.trans ?_)
    linear_combination (-(2 * d : ℝ) ^ n) * h'
  rw [sum_add_distrib, sum_comm, sum_congr rfl fun i _ => hone' i] at hmain
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hmain
  push_cast at hmain
  refine le_of_mul_le_mul_right (hmain.trans (le_of_eq ?_)) hpow
  ring

/-- **Transfer.** A lower bound for the share of independent transversals in all graphs is a lower
bound for the probability that independent values have no conflict. -/
theorem transfer (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    {δ c : ℝ} (hc : ManyTransversals n δ c) (hδ : 0 < δ)
    (hsum : ∀ i, ∀ᵐ x ∂μ i, ∑ j ∈ univ.erase i, (μ j).real {y | C i j x y} ≤ 1 / 2)
    (hone : ∀ i j, j ≠ i → ∀ᵐ x ∂μ i, (μ j).real {y | C i j x y} ≤ δ / 2) :
    c ≤ (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} := by
  set P := (Measure.pi μ).real {x | ∀ i j, i ≠ j → ¬ C i j (x i) (x j)} with hP
  -- take `d = N ^ 3` and leave `2 N ^ 2` positions empty
  have h : ∀ N : ℕ, c ≤ P + n * (1 + 2 * n + 2 * n ^ 2 / δ ^ 2) * (1 / ((N : ℝ) + 1)) := by
    intro N
    have hs := transfer_step (d := (N + 1) ^ 3) (K := (N + 1) ^ 2) (M := 2 * N * (N + 1) ^ 2)
      hC hmeas hc hδ hsum hone (Nat.one_le_pow _ _ N.succ_pos) (by positivity) (by ring)
    refine hs.trans (le_of_eq ?_)
    push_cast
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ge_of_tendsto' (x := Filter.atTop) ?_ h
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (n * (1 + 2 * n + 2 * n ^ 2 / δ ^ 2) : ℝ) |>.const_add P

end
end LocalLemma
