module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Semicontinuity.Basic
public import PerfectRows.Entropy
public import PerfectRows.Second

/-!
# The entropy of a random independent set of a perfect graph

`bethe K p` is a sum over all cliques, by inclusion and exclusion. For a perfect graph it is at most
the largest entropy with marginals `p` (`bethe_le_entMax`). At a maximum of the difference
the second derivatives in all directions, weighted by the covariances, have a sum that is not
negative, by the description of the polytope in `Polytope`; this leaves only the vertices.
-/

@[expose] public noncomputable section
open Finset Filter Topology Real
open scoped Classical
namespace PerfectRows

variable {V : Type*} [Fintype V] {K : SimpleGraph V} {μ ν : Finset V → ℝ} {p q : V → ℝ}

/-- The nonempty cliques. -/
def cliques (K : SimpleGraph V) : Finset (Finset V) := {A | A.Nonempty ∧ K.IsClique (A : Set V)}

theorem mem_cliques {A : Finset V} : A ∈ cliques K ↔ A.Nonempty ∧ K.IsClique (A : Set V) := by
  simp [cliques]

/-- The sign of inclusion and exclusion. -/
def sgn (A B : Finset V) : ℝ := (-1) ^ #A * (-1) ^ #B

/-- The entropy of the choice of at most one element of `B`. -/
def cell (p : V → ℝ) (B : Finset V) : ℝ :=
  ∑ v ∈ B, negMulLog (p v) + negMulLog (1 - ∑ v ∈ B, p v)

/-- The Bethe entropy. -/
def bethe (K : SimpleGraph V) (p : V → ℝ) : ℝ :=
  ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * cell p B

omit [Fintype V] in
theorem alternating (A D : Finset V) :
    ∑ B ∈ A.powerset, sgn A B * (if D ⊆ B then 1 else 0) = if A = D then 1 else 0 := by
  by_cases hD : D ⊆ A
  · have h := prod_add (fun _ : V => (1 : ℝ)) (fun v => if v ∈ D then 0 else -1) A
    have h1 : ∏ v ∈ A, ((1 : ℝ) + if v ∈ D then 0 else -1) = if A = D then 1 else 0 := by
      by_cases hAD : A = D
      · subst hAD
        rw [ite_eq_left rfl]
        exact prod_eq_one fun v hv => by simp [hv]
      · rw [ite_eq_right hAD]
        obtain ⟨v, hv, hvD⟩ := not_subset.mp fun h => hAD (Subset.antisymm h hD)
        exact prod_eq_zero hv (by simp [hvD])
    rw [← h1, h]
    refine sum_congr rfl fun B hB => ?_
    rw [mem_powerset] at hB
    rw [prod_const_one, one_mul]
    by_cases hDB : D ⊆ B
    · rw [ite_eq_left hDB, mul_one, prod_congr rfl (g := fun _ => (-1 : ℝ)) fun v hv => by
        exact ite_eq_right fun h => (Finset.mem_sdiff.mp hv).2 (hDB h), prod_const, sgn, ← card_sdiff_add_card_eq_card hB,
        pow_add, mul_assoc, ← mul_pow]
      norm_num
    · rw [ite_eq_right hDB, mul_zero]
      obtain ⟨v, hv, hvB⟩ := not_subset.mp hDB
      exact (prod_eq_zero (Finset.mem_sdiff.mpr ⟨hD hv, hvB⟩) (by simp [hv])).symm
  · rw [ite_eq_right (show A ≠ D by rintro rfl; exact hD (Subset.refl _))]
    refine sum_eq_zero fun B hB => ?_
    rw [ite_eq_right fun h => hD (h.trans (mem_powerset.mp hB)), mul_zero]

omit [Fintype V] in
theorem isClique_mono {A B : Finset V} (hA : K.IsClique (A : Set V)) (h : B ⊆ A) :
    K.IsClique (B : Set V) := hA.subset (coe_subset.mpr h)

omit [Fintype V] in
theorem isClique_one (v : V) : K.IsClique (({v} : Finset V) : Set V) := by simp

/-! ### Covariances -/

/-- The covariances of the law `μ` with marginals `p`. -/
def cov (μ : Finset V → ℝ) (p : V → ℝ) : Matrix V V ℝ :=
  fun v w => ∑ T, μ T * (ind T v - p v) * (ind T w - p w)

/-- The deviation of a linear function from its mean. -/
def dev (p η : V → ℝ) (T : Finset V) : ℝ := ∑ v, η v * (ind T v - p v)

theorem IsLaw.sum_dev (h : IsLaw K ν q) (η : V → ℝ) :
    ∑ T, ν T * dev p η T = ∑ v, η v * (q v - p v) := by
  simp only [dev, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← h.marg v]
  have : ∀ T, ν T * (η v * (ind T v - p v)) = η v * (ν T * ind T v) - η v * p v * ν T :=
    fun T => by ring
  simp only [this]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h.sum]
  ring

theorem IsLaw.sum_dev_self (h : IsLaw K μ p) (η : V → ℝ) : ∑ T, μ T * dev p η T = 0 := by
  rw [h.sum_dev]
  exact sum_eq_zero fun v _ => by ring

theorem IsLaw.cov_mulVec (h : IsLaw K μ p) (η : V → ℝ) (v : V) :
    ∑ T, μ T * dev p η T * ind T v = (cov μ p).mulVec η v := by
  have h1 : (cov μ p).mulVec η v = ∑ T, μ T * dev p η T * (ind T v - p v) := by
    simp only [Matrix.mulVec, dotProduct, cov, dev, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun w _ => by ring
  rw [h1]
  simp only [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, h.sum_dev_self]
  ring

theorem IsLaw.quadratic (h : IsLaw K μ p) (η : V → ℝ) :
    ∑ v, η v * (cov μ p).mulVec η v = ∑ T, μ T * dev p η T ^ 2 := by
  simp only [← h.cov_mulVec, mul_sum]
  rw [sum_comm]
  have h1 : ∀ T, ∑ v, η v * (μ T * dev p η T * ind T v) =
      μ T * dev p η T ^ 2 + (∑ v, η v * p v) * (μ T * dev p η T) := by
    intro T
    have h2 : ∑ v, η v * ind T v = dev p η T + ∑ v, η v * p v := by
      rw [dev, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    calc _ = μ T * dev p η T * ∑ v, η v * ind T v := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
      _ = _ := by rw [h2]; ring
  simp only [h1]
  rw [sum_add_distrib, ← mul_sum, h.sum_dev_self, mul_zero, add_zero]

/-- The variance of the number of chosen vertices in a clique. -/
theorem IsLaw.var_clique (h : IsLaw K μ p) {B : Finset V} (hB : K.IsClique (B : Set V)) :
    ∑ v ∈ B, ∑ w ∈ B, cov μ p v w = ∑ v ∈ B, p v - (∑ v ∈ B, p v) ^ 2 := by
  set P := ∑ v ∈ B, p v with hP
  have h1 : ∑ v ∈ B, ∑ w ∈ B, cov μ p v w = ∑ T, μ T * (∑ v ∈ B, ind T v - P) ^ 2 := by
    simp only [cov]
    rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [hP, ← sum_sub_distrib, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by ring
  have h2 : ∑ T, μ T * ∑ v ∈ B, ind T v = P := by
    have := h.sum_marg (fun _ => 1) B
    simpa only [one_mul] using this.symm
  have h3 : ∀ T, μ T * (∑ v ∈ B, ind T v - P) ^ 2 =
      (1 - 2 * P) * (μ T * ∑ v ∈ B, ind T v) + P ^ 2 * μ T := by
    intro T
    by_cases hT : Indep K T
    · have h4 : (∑ v ∈ B, ind T v) ^ 2 = ∑ v ∈ B, ind T v := by
        have h5 := indep_clique hT hB
        have h6 : ∑ v ∈ B, ind T v = ((∑ v ∈ B, (if v ∈ T then 1 else 0) : ℕ) : ℝ) := by
          simp [ind]
        rw [h6]
        interval_cases (∑ v ∈ B, (if v ∈ T then 1 else 0) : ℕ) <;> norm_num
      linear_combination μ T * h4
    · rw [h.indep T hT]; ring
  rw [h1]
  simp only [h3]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, h.sum]
  ring

theorem IsLaw.var_one (h : IsLaw K μ p) (v : V) : cov μ p v v = p v - p v ^ 2 := by
  simpa using h.var_clique (isClique_one v)

theorem cov_isHermitian : (cov μ p).IsHermitian := by
  ext v w
  simp only [Matrix.conjTranspose_apply, star_trivial, cov]
  exact sum_congr rfl fun T _ => by ring

/-- Directions `η i` whose images under the covariance matrix `C` give back `C`. -/
theorem IsLaw.exists_directions (h : IsLaw K μ p) : ∃ η : V → V → ℝ,
    (∀ v w, ∑ i, (cov μ p).mulVec (η i) v * (cov μ p).mulVec (η i) w = cov μ p v w) ∧
      ∑ i, ∑ v, η i v * (cov μ p).mulVec (η i) v = (cov μ p).rank := by
  have hC : (cov μ p).IsHermitian := cov_isHermitian
  let U : V → V → ℝ := fun i => ⇑(hC.eigenvectorBasis i)
  let l : V → ℝ := hC.eigenvalues
  have hU : ∀ i, (cov μ p).mulVec (U i) = l i • U i := fun i => hC.mulVec_eigenvectorBasis i
  have hone : ∀ i, ∑ v, U i v * U i v = 1 := fun i => by
    have h1 := EuclideanSpace.real_norm_sq_eq (hC.eigenvectorBasis i)
    rw [hC.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
    rw [h1]
    exact sum_congr rfl fun v _ => (sq _).symm
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h1 := h.quadratic (U i)
    simp only [hU, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ v, U i v * (l i * U i v) = l i * ∑ v, U i v * U i v := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [h2, hone, mul_one] at h1
    rw [h1]
    exact sum_nonneg fun T _ => mul_nonneg (h.nonneg T) (sq_nonneg _)
  have hs : ∀ i v, (cov μ p).mulVec ((√(l i))⁻¹ • U i) v = √(l i) * U i v := fun i v => by
    rw [Matrix.mulVec_smul, hU]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases (hl i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 := sqrt_pos.mpr h0
      have h2 := mul_self_sqrt (hl i)
      field_simp
      linear_combination -(U i v) * h2
  refine ⟨fun i => (√(l i))⁻¹ • U i, fun v w => ?_, ?_⟩
  · have h1 : (cov μ p) v w = ∑ i, U i v * l i * U i w := by
      conv_lhs => rw [hC.spectral_theorem, Unitary.conjStarAlgAut_apply]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, U, l, Matrix.star_apply]
    rw [h1]
    refine sum_congr rfl fun i _ => ?_
    rw [hs, hs]
    linear_combination (U i v * U i w) * mul_self_sqrt (hl i)
  · rw [hC.rank_eq_card_non_zero_eigs, Fintype.card_subtype, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [hs, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ v, (√(l i))⁻¹ * U i v * (√(l i) * U i v) =
        ((√(l i))⁻¹ * √(l i)) * ∑ v, U i v * U i v := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [h2, hone, mul_one]
    rcases (hl i).eq_or_lt with h0 | h0
    · rw [ite_eq_right fun h3 => h3 h0.symm, ← h0]; simp
    · rw [ite_eq_left h0.ne', inv_mul_cancel₀ (sqrt_pos.mpr h0).ne']

/-- The sharp cliques of `p` without superfluous vertices. -/
def sharp (K : SimpleGraph V) (p : V → ℝ) : Finset (Finset V) :=
  {A ∈ cliques K | ∑ v ∈ A, p v = 1 ∧ ∀ v ∈ A, p v ≠ 0}

/-- The covariance matrix of the law with the largest entropy has at least the rank given by the
description of the polytope by cliques. -/
theorem IsMaxLaw.card_le_rank (hK : Perfect K) (hμ : IsMaxLaw K μ p) :
    #{v | p v ≠ 0} ≤ (cov μ p).rank + #(sharp K p) := by
  have hp := hμ.1.poly
  let b : {v // p v = 0} ⊕ sharp K p → V → ℝ :=
    Sum.elim (fun v => Pi.single v.1 1) fun A => ind A.1
  have hker : LinearMap.ker (cov μ p).mulVecLin ≤ Submodule.span ℝ (Set.range b) := by
    intro x hx
    by_contra hxs
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hxs
    have hb : ∀ i, f (b i) = 0 := fun i => hf (Submodule.subset_span ⟨i, rfl⟩)
    let δ : V → ℝ := fun v => f (Pi.single v 1)
    have hfd : ∀ y : V → ℝ, f y = ∑ v, y v * δ v := fun y => by
      have h1 : y = ∑ v, y v • (Pi.single v 1 : V → ℝ) := by
        ext w; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h1]
      simp [δ]
    have hd0 : ∀ v, p v = 0 → δ v = 0 := fun v hv => hb (Sum.inl ⟨v, hv⟩)
    have hdA : ∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, p v = 1 → ∑ v ∈ A, δ v = 0 := by
      intro A hA h1
      have e : ∀ g : V → ℝ, (∀ v, p v = 0 → g v = 0) → ∑ v ∈ A with p v ≠ 0, g v = ∑ v ∈ A, g v :=
        fun g hg => sum_filter_of_ne fun v _ h2 h3 => h2 (hg v h3)
      have hs : ({v ∈ A | p v ≠ 0} : Finset V) ∈ sharp K p := by
        rw [sharp, mem_filter, mem_cliques]
        refine ⟨⟨?_, isClique_mono hA (filter_subset _ _)⟩, (e p fun v h => h).trans h1,
          fun v hv => (mem_filter.mp hv).2⟩
        by_contra h2
        rw [not_nonempty_iff_eq_empty] at h2
        have h3 := e p fun v h => h
        rw [h2, h1, sum_empty] at h3
        exact zero_ne_one h3
      have h2 := hb (Sum.inr ⟨_, hs⟩)
      rw [hfd] at h2
      refine (e δ hd0).symm.trans (Eq.trans ?_ h2)
      simp only [b, Sum.elim_inr, ind, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), Poly K fun v => p v + t * δ v := by
      have hc : Continuous fun t : ℝ => fun v => p v + t * δ v := by fun_prop
      have h1 := hc.continuousAt (x := 0)
      have h2 : (fun v => p v + 0 * δ v) = p := by ext v; ring
      rw [ContinuousAt, h2] at h1
      filter_upwards [h1.eventually (eventually_poly hp)] with t ht
      refine ht (fun v hv => by rw [hv, hd0 v hv]; simp) fun A hA h3 => ?_
      rw [sum_add_distrib, ← mul_sum, h3, hdA A hA h3]
      simp
    have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), Poly K fun v => p v + -t * δ v := by
      have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact hc.eventually hsmall
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      (((hsmall.and hneg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
        self_mem_nhdsWithin).exists
    replace ht : 0 < t := ht
    obtain ⟨ν, hν⟩ := exists_law hK h1
    obtain ⟨ν', hν'⟩ := exists_law hK h2
    have hsupp : ∀ T, μ T = 0 → ν T = 0 := fun T hT => by
      have h3 := hν.mix hν' (t := 1 / 2) (by norm_num) (by norm_num)
      have h4 : (fun v => (1 - 1 / 2 : ℝ) * (p v + t * δ v) + 1 / 2 * (p v + -t * δ v)) = p := by
        ext v; ring
      rw [h4] at h3
      have h5 : (1 - 1 / 2 : ℝ) * ν T + 1 / 2 * ν' T = 0 := hμ.support h3 hT
      have h6 := hν.nonneg T
      have h7 := hν'.nonneg T
      linarith
    have hx0 : (cov μ p).mulVec x = 0 := hx
    have h3 := hμ.1.quadratic x
    rw [hx0] at h3
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h3
    have h4 := (sum_eq_zero_iff_of_nonneg fun T _ =>
      mul_nonneg (hμ.1.nonneg T) (sq_nonneg (dev p x T))).mp h3.symm
    have h5 : ∑ T, ν T * dev p x T = 0 := sum_eq_zero fun T hT => by
      rcases mul_eq_zero.mp (h4 T hT) with h6 | h6
      · rw [hsupp T h6, zero_mul]
      · rw [pow_eq_zero_iff two_ne_zero |>.mp h6, mul_zero]
    rw [hν.sum_dev] at h5
    have h6 : ∑ v, x v * (p v + t * δ v - p v) = t * f x := by
      rw [hfd, mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [h6] at h5
    exact (mul_ne_zero ht.ne' hfx) h5
  have h1 := Submodule.finrank_mono hker
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) ≤ #{v | p v = 0} + #(sharp K p) := by
    refine (finrank_range_le_card b).trans (le_of_eq ?_)
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_coe]
  have h3 := LinearMap.finrank_range_add_finrank_ker (cov μ p).mulVecLin
  have h4 : #{v | p v = 0} + #{v | p v ≠ 0} = Fintype.card V := by
    rw [← card_univ]; exact card_filter_add_card_filter_not _
  rw [Module.finrank_pi, Matrix.finrank_range_mulVecLin] at h3
  omega

/-! ### The second derivative -/

/-- The second derivative of `cell` at `p` in the direction `δ`. -/
def curv (p δ : V → ℝ) (B : Finset V) : ℝ :=
  ∑ v ∈ B, -(δ v ^ 2 / p v) + -((-∑ v ∈ B, δ v) ^ 2 / (1 - ∑ v ∈ B, p v))

omit [Fintype V] in
theorem tw_cell {δ : V → ℝ} {B : Finset V} (h0 : ∀ v, 0 ≤ p v) (h1 : ∑ v ∈ B, p v ≤ 1)
    (h2 : ∀ v, p v = 0 → δ v = 0) (h3 : ∑ v ∈ B, p v = 1 → ∑ v ∈ B, δ v = 0) :
    Tw (fun t => cell (fun v => p v + t * δ v) B) (curv p δ B) := by
  refine (Tw.sum B fun v _ => tw_negMulLog (h0 v) (h2 v)).add ?_
  have h4 := tw_negMulLog (a := 1 - ∑ v ∈ B, p v) (b := -∑ v ∈ B, δ v) (by linarith)
    fun h => by rw [h3 (by linarith), neg_zero]
  convert h4 using 3
  rw [sum_add_distrib, ← mul_sum]
  ring

/-- The condition at a maximum in the direction of the covariances with `η`. -/
theorem IsMaxLaw.second_order (hK : Perfect K) (hμ : IsMaxLaw K μ p) {ε : ℝ}
    (hmax : ∀ q, Poly K q → bethe K q + ε * ∑ v, q v ^ 2 - entMax K q ≤
      bethe K p + ε * ∑ v, p v ^ 2 - entMax K p) (η : V → ℝ) :
    ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * curv p ((cov μ p).mulVec η) B +
      ε * (2 * ∑ v, (cov μ p).mulVec η v ^ 2) + ∑ v, η v * (cov μ p).mulVec η v ≤ 0 := by
  set δ := (cov μ p).mulVec η with hδ
  have hp := hμ.1.poly
  have d0 : ∀ v, p v = 0 → δ v = 0 := fun v hv => by
    rw [hδ, ← hμ.1.cov_mulVec]
    refine sum_eq_zero fun T hT => ?_
    have h1 := hμ.1.marg v
    rw [hv] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun T _ =>
      mul_nonneg (hμ.1.nonneg T) (ind_nonneg T v)).mp h1 T hT
    linear_combination dev p η T * h2
  have dA : ∀ B : Finset V, K.IsClique (B : Set V) → ∑ v ∈ B, p v = 1 → ∑ v ∈ B, δ v = 0 := by
    intro B hB h1
    have h2 := hμ.1.sum_marg (fun _ => 1) B
    simp only [one_mul, h1] at h2
    have h3 : ∑ T, μ T * (1 - ∑ v ∈ B, ind T v) = 0 := by
      simp only [mul_sub, mul_one]
      rw [sum_sub_distrib, hμ.1.sum, ← h2, sub_self]
    have h4 := (sum_eq_zero_iff_of_nonneg fun T _ => by
      by_cases hT : Indep K T
      · exact mul_nonneg (hμ.1.nonneg T) (sub_nonneg.mpr (sum_ind_le hT hB))
      · rw [hμ.1.indep T hT, zero_mul]).mp h3
    calc ∑ v ∈ B, δ v = ∑ T, dev p η T * (μ T * ∑ v ∈ B, ind T v) := by
          simp only [hδ, ← hμ.1.cov_mulVec, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun T _ => sum_congr rfl fun v _ => by ring
      _ = ∑ T, μ T * dev p η T := sum_congr rfl fun T hT => by
          linear_combination -dev p η T * h4 T hT
      _ = 0 := hμ.1.sum_dev_self η
  obtain ⟨a, ha⟩ := ent_le hμ (ζ := dev p η) (δ := δ) (hμ.1.sum_dev_self η) (hμ.1.cov_mulVec η)
  set κ := ∑ v, η v * δ v with hκ
  have tb : Tw (fun t => bethe K fun v => p v + t * δ v)
      (∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * curv p δ B) :=
    Tw.sum _ fun A hA => Tw.sum _ fun B hB => by
      have hB' := isClique_mono (mem_cliques.mp hA).2 (mem_powerset.mp hB)
      exact (tw_cell hp.1 (hp.2 B hB') d0 (dA B hB')).const_mul _
  have ts : Tw (fun t => ε * ∑ v, (p v + t * δ v) ^ 2) (ε * (2 * ∑ v, δ v ^ 2)) := by
    refine Tw.const_mul ?_ ε
    have h1 := (tw_line (∑ v, p v ^ 2) (2 * ∑ v, p v * δ v)).add (tw_sq (∑ v, δ v ^ 2))
    rw [zero_add] at h1
    convert h1 using 2 with t
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have tl := (tw_log_sum hμ.1.nonneg hμ.1.sum (hμ.1.sum_dev_self η)).const_mul (-1)
  have tq := (tw_line (-ent μ) (-a)).add (tw_sq κ)
  have tw := (tb.add ts).add (tq.add tl)
  have hm : IsLocalMax (fun t : ℝ => bethe K (fun v => p v + t * δ v) +
      ε * ∑ v, (p v + t * δ v) ^ 2 + (-ent μ + t * -a + κ * t ^ 2 +
        -1 * log (∑ T, μ T * exp (t * dev p η T)))) 0 := by
    filter_upwards [ha] with t ht
    obtain ⟨ν, hν⟩ := exists_isMaxLaw hK ht.1.poly
    have h1 := ht.2 ν hν.1
    have h2 := hmax _ ht.1.poly
    rw [entMax_eq hν, entMax_eq hμ] at h2
    have h3 : ∑ T, ν T * dev p η T = t * κ := by
      rw [hν.1.sum_dev, hκ, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [h3] at h1
    simp only [zero_mul, add_zero, exp_zero, mul_one, hμ.1.sum, log_one]
    linarith
  have h := tw.nonpos hm
  rw [← hμ.1.quadratic η] at h
  linarith

/-- The sum over the directions. -/
theorem IsLaw.trace (h : IsLaw K μ p) {η : V → V → ℝ}
    (hη : ∀ v w, ∑ i, (cov μ p).mulVec (η i) v * (cov μ p).mulVec (η i) w = cov μ p v w) :
    ∑ i, ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * curv p ((cov μ p).mulVec (η i)) B =
      #(sharp K p) - #{v | p v ≠ 0} := by
  have hp := h.poly
  have h1 : ∀ B : Finset V, K.IsClique (B : Set V) →
      ∑ i, curv p ((cov μ p).mulVec (η i)) B =
        (if ∑ v ∈ B, p v = 1 then 1 else 0) - ∑ v with p v ≠ 0, if {v} ⊆ B then 1 else 0 := by
    intro B hB
    simp only [curv, sum_add_distrib, sum_neg_distrib, neg_sq, ← sum_div]
    rw [sum_comm]
    simp only [← sum_div]
    have h2 : ∀ v, ∑ i, (cov μ p).mulVec (η i) v ^ 2 = p v - p v ^ 2 := fun v => by
      rw [← h.var_one, ← hη]; exact sum_congr rfl fun i _ => sq _
    have h3 : ∑ i, (∑ v ∈ B, (cov μ p).mulVec (η i) v) ^ 2 =
        ∑ v ∈ B, p v - (∑ v ∈ B, p v) ^ 2 := by
      rw [← h.var_clique hB]
      simp only [← hη, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    have h4 : ∑ v ∈ B, (p v - p v ^ 2) / p v =
        (∑ v with p v ≠ 0, if {v} ⊆ B then (1 : ℝ) else 0) - ∑ v ∈ B, p v := by
      have h5 : (∑ v with p v ≠ 0, if {v} ⊆ B then (1 : ℝ) else 0) =
          ∑ v ∈ B, if p v ≠ 0 then 1 else 0 := by
        simp only [singleton_subset_iff]
        rw [sum_filter, ← univ_inter B, ← sum_ite_mem]
        exact sum_congr rfl fun v _ => by split_ifs <;> simp_all
      rw [h5, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : p v = 0
      · simp [hv]
      · rw [ite_eq_left hv]; field_simp
    simp only [h2, h3, h4]
    by_cases hP : ∑ v ∈ B, p v = 1
    · rw [hP]; simp
    · have : 1 - ∑ v ∈ B, p v ≠ 0 := fun h' => hP (by linarith)
      rw [ite_eq_right hP]
      have h6 : (∑ v ∈ B, p v - (∑ v ∈ B, p v) ^ 2) / (1 - ∑ v ∈ B, p v) = ∑ v ∈ B, p v := by
        field_simp
      rw [h6]; ring
  have h2 : ∀ A ∈ cliques K, ∑ B ∈ A.powerset,
      sgn A B * (if ∑ v ∈ B, p v = 1 then 1 else 0) =
        if ∑ v ∈ A, p v = 1 ∧ ∀ v ∈ A, p v ≠ 0 then 1 else 0 := by
    intro A hA
    by_cases hs : ∑ v ∈ A, p v = 1
    · have h3 := alternating A {v ∈ A | p v ≠ 0}
      have h4 : A = {v ∈ A | p v ≠ 0} ↔ ∑ v ∈ A, p v = 1 ∧ ∀ v ∈ A, p v ≠ 0 := by
        rw [eq_comm, filter_eq_self]
        exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
      rw [← if_congr h4 rfl rfl, ← h3]
      refine sum_congr rfl fun B hB => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      rw [mem_powerset] at hB
      have h5 := sum_sdiff (f := p) hB
      constructor
      · intro h6 v hv
        rw [mem_filter] at hv
        by_contra hvB
        have h7 : ∑ v ∈ A \ B, p v = 0 := by linarith
        exact hv.2 ((sum_eq_zero_iff_of_nonneg fun v _ => hp.1 v).mp h7 v
          (Finset.mem_sdiff.mpr ⟨hv.1, hvB⟩))
      · intro h6
        have h7 : ∑ v ∈ A \ B, p v = 0 := sum_eq_zero fun v hv => by
          by_contra h8
          replace hv := Finset.mem_sdiff.mp hv
          exact hv.2 (h6 (mem_filter.mpr ⟨hv.1, h8⟩))
        linarith
    · rw [ite_eq_right fun h => hs h.1]
      refine sum_eq_zero fun B hB => ?_
      rw [ite_eq_right fun h3 => ?_, mul_zero]
      have h4 := sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hB) fun v _ _ => hp.1 v
      exact hs (le_antisymm (hp.2 A (mem_cliques.mp hA).2) (h3 ▸ h4))
  rw [sum_comm]
  have h3 : ∀ A ∈ cliques K, ∑ i, ∑ B ∈ A.powerset,
      sgn A B * curv p ((cov μ p).mulVec (η i)) B =
        (if ∑ v ∈ A, p v = 1 ∧ ∀ v ∈ A, p v ≠ 0 then 1 else 0) -
          ∑ v with p v ≠ 0, if A = {v} then 1 else 0 := by
    intro A hA
    rw [sum_comm, ← h2 A hA]
    have h4 : ∑ v with p v ≠ 0, (if A = {v} then (1 : ℝ) else 0) =
        ∑ B ∈ A.powerset, sgn A B * ∑ v with p v ≠ 0, if {v} ⊆ B then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => (alternating A {v}).symm
    rw [h4, ← sum_sub_distrib]
    refine sum_congr rfl fun B hB => ?_
    rw [← mul_sum, h1 B (isClique_mono (mem_cliques.mp hA).2 (mem_powerset.mp hB)), mul_sub]
  rw [sum_congr rfl h3, sum_sub_distrib, sum_boole, sum_comm]
  congr 1
  rw [card_eq_sum_ones]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq', ite_eq_left (mem_cliques.mpr ⟨singleton_nonempty v, isClique_one v⟩)]

/-! ### The inequality -/

omit [Fintype V] in
theorem isCompact_poly : IsCompact {p | Poly K p} := by
  refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun p hp v _ => ⟨hp.1 v, by simpa using hp.2 {v} (isClique_one v)⟩
  refine IsClosed.and ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const

theorem continuous_bethe : Continuous (bethe K) := by
  unfold bethe cell
  fun_prop

theorem bethe_vertex (hp : Poly K p) (h : ∀ v, p v = 0 ∨ p v = 1) : bethe K p = 0 := by
  refine sum_eq_zero fun A hA => sum_eq_zero fun B hB => ?_
  have hB' := isClique_mono (mem_cliques.mp hA).2 (mem_powerset.mp hB)
  have h1 : ∑ v ∈ B, negMulLog (p v) = 0 := sum_eq_zero fun v _ => by
    rcases h v with h | h <;> simp [h]
  have h2 : ∑ v ∈ B, p v = (#{v ∈ B | p v = 1} : ℕ) := by
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun v _ => by rcases h v with h | h <;> simp [h]
  have h3 := hp.2 B hB'
  rw [h2] at h3
  have h4 : #{v ∈ B | p v = 1} ≤ 1 := by exact_mod_cast h3
  have h5 : negMulLog (1 - ∑ v ∈ B, p v) = 0 := by
    rw [h2]
    interval_cases #{v ∈ B | p v = 1} <;> simp
  rw [cell, h1, h5]; simp

/-- **The entropy inequality for perfect graphs.** -/
theorem bethe_le_entMax (hK : Perfect K) (hp : Poly K p) : bethe K p ≤ entMax K p := by
  by_contra hcon
  push Not at hcon
  let ε : ℝ := (bethe K p - entMax K p) / (Fintype.card V + 1)
  have ε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hε : ε * (Fintype.card V + 1) = bethe K p - entMax K p :=
    div_mul_cancel₀ _ (by positivity)
  have hc : Continuous fun q : V → ℝ => bethe K q + ε * ∑ v, q v ^ 2 :=
    continuous_bethe.add (by fun_prop)
  have husc : UpperSemicontinuousOn (fun q : V → ℝ => bethe K q + ε * ∑ v, q v ^ 2 - entMax K q)
      {q | Poly K q} := by
    intro q hq y hy
    let e := (y - (bethe K q + ε * ∑ v, q v ^ 2 - entMax K q)) / 2
    have e0 : 0 < e := half_pos (sub_pos.mpr hy)
    have h1 := hc.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ e0) :
      ∀ᶠ z in 𝓝 (bethe K q + ε * ∑ v, q v ^ 2), z < bethe K q + ε * ∑ v, q v ^ 2 + e)
    have h2 := lt_entMax hK hq (sub_lt_self (entMax K q) e0)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with r h1 h2 hr
    have h3 := h2 hr
    have h4 : 2 * e = y - (bethe K q + ε * ∑ v, q v ^ 2 - entMax K q) := mul_div_cancel₀ _ two_ne_zero
    linarith
  obtain ⟨q, hq, hmax⟩ := husc.exists_isMaxOn ⟨p, hp⟩ isCompact_poly
  obtain ⟨μ, hμ⟩ := exists_isMaxLaw hK hq
  obtain ⟨η, h1, h2⟩ := hμ.1.exists_directions
  have h3 := sum_nonpos fun i (_ : i ∈ univ) =>
    hμ.second_order hK (fun r hr => hmax hr) (η i)
  rw [sum_add_distrib, sum_add_distrib, h2, hμ.1.trace h1, ← mul_sum, ← mul_sum, sum_comm] at h3
  have h4 : ∀ v, ∑ i, (cov μ q).mulVec (η i) v ^ 2 = q v - q v ^ 2 := fun v => by
    rw [← hμ.1.var_one, ← h1]; exact sum_congr rfl fun i _ => sq _
  simp only [h4] at h3
  have h5 : (#{v | q v ≠ 0} : ℝ) ≤ (cov μ q).rank + #(sharp K q) := by
    exact_mod_cast hμ.card_le_rank hK
  have h6 : ∀ v, q v ≤ 1 := fun v => by simpa using hq.2 {v} (isClique_one v)
  have h7 : ∀ v, 0 ≤ q v - q v ^ 2 := fun v => by nlinarith [hq.1 v, h6 v]
  have h8 : ∑ v, (q v - q v ^ 2) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun v _ => h7 v)
    by_contra h9
    push Not at h9
    have := mul_pos ε0 (mul_pos two_pos h9)
    linarith
  have h9 : ∀ v, q v = 0 ∨ q v = 1 := fun v => by
    have h10 := (sum_eq_zero_iff_of_nonneg fun v _ => h7 v).mp h8 v (mem_univ v)
    rcases mul_eq_zero.mp (show q v * (1 - q v) = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (by linarith)]
  have h10 := hmax hp
  simp only [Set.mem_ofPred_eq, bethe_vertex hq h9, entMax_eq hμ] at h10
  have h11 : ∑ v, q v ^ 2 ≤ Fintype.card V := by
    rw [← card_univ, card_eq_sum_ones]
    push_cast
    exact sum_le_sum fun v _ => pow_le_one₀ (hq.1 v) (h6 v)
  have h12 := mul_le_mul_of_nonneg_left h11 ε0.le
  have h13 := mul_nonneg ε0.le (sum_nonneg fun v (_ : v ∈ univ) => sq_nonneg (p v))
  linarith [hμ.1.ent_nonneg]

end PerfectRows
