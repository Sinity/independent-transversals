module

public import PerfectRows.Main

/-!
# Weights on the labels

If the labels also have weights `w > 0`, the bound for perfect conflict graphs gets the factor
`∏ v, w v ^ (m v / 2)`, the product of the geometric means of the rows (Theorem 10.4 (b) of special
classes). `ent_add_le_log` is the inequality of Jensen behind it, for any law with the marginals `x`.
-/

@[expose] public noncomputable section
open Finset Real PerfectRows
open UnusedClasses (transversals)
open scoped Classical
namespace WeightedClasses

section General

variable {V ι : Type*} [Fintype V] [Fintype ι] {K : SimpleGraph V} {row : V → ι} {x y : V → ℝ}
  {μ : Finset V → ℝ}

/-- A law with these marginals charges only sets that meet every row. -/
theorem mem_fullSets (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) (hμ : IsLaw K μ x) :
    ∀ T, μ T ≠ 0 → T ∈ fullSets K row := by
  intro T hT
  have hI : Indep K T := by
    by_contra h; exact hT (hμ.indep T h)
  refine mem_filter.mpr ⟨mem_univ T, hI, fun r => ?_⟩
  have h4 := hμ.sum_marg (fun _ => 1) {v | row v = r}
  simp only [one_mul, h1] at h4
  have h5 : ∑ T, μ T * (1 - ∑ v with row v = r, ind T v) = 0 := by
    simp only [mul_sub, mul_one]
    rw [sum_sub_distrib, hμ.sum, ← h4, sub_self]
  have h6 := (sum_eq_zero_iff_of_nonneg fun T _ => by
    by_cases hT : Indep K T
    · exact mul_nonneg (hμ.nonneg T) (sub_nonneg.mpr (sum_ind_le hT (isClique_row hrow r)))
    · rw [hμ.indep T hT, zero_mul]).mp h5 T (mem_univ T)
  have h7 := (mul_eq_zero.mp h6).resolve_left hT
  by_contra h8
  push Not at h8
  rw [sum_eq_zero fun v hv => ?_] at h7
  · norm_num at h7
  · unfold ind
    exact ite_eq_right fun h9 => h8 v h9 (mem_filter.mp hv).2

theorem ne_zero_of_law (hμ : IsLaw K μ x) (hxy : ∀ v, x v ≠ 0 → y v ≠ 0) :
    ∀ T, μ T ≠ 0 → ∀ v ∈ T, y v ≠ 0 := by
  intro T hT v hv
  refine hxy v fun h4 => ?_
  have h5 := hμ.marg v
  rw [h4] at h5
  have h6 := (sum_eq_zero_iff_of_nonneg fun T _ =>
    mul_nonneg (hμ.nonneg T) (ind_nonneg T v)).mp h5 T (mem_univ T)
  simp only [ind, hv, ite_true, mul_one] at h6
  exact hT h6

/-- Some transversal has a positive weight. -/
theorem pos_of_law (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) (hμ : IsLaw K μ x) (hy : ∀ v, 0 ≤ y v)
    (hxy : ∀ v, x v ≠ 0 → y v ≠ 0) {S : Finset V} (hS : μ S ≠ 0) :
    0 < ∑ T ∈ fullSets K row, ∏ v ∈ T, y v :=
  sum_pos' (fun _ _ => prod_nonneg fun v _ => hy v) ⟨S, mem_fullSets hrow h1 hμ S hS,
    prod_pos fun v hv => lt_of_le_of_ne (hy v) (ne_zero_of_law hμ hxy S hS v hv).symm⟩

theorem ent_add_le_log (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) (hμ : IsLaw K μ x) (hy : ∀ v, 0 ≤ y v)
    (hxy : ∀ v, x v ≠ 0 → y v ≠ 0) :
    ent μ + ∑ v, x v * log (y v) ≤ log (∑ T ∈ fullSets K row, ∏ v ∈ T, y v) := by
  have full := mem_fullSets hrow h1 hμ
  have pos := ne_zero_of_law hμ hxy
  set Z := ∑ T ∈ fullSets K row, ∏ v ∈ T, y v with hZ
  have p0 : ∀ T : Finset V, 0 ≤ ∏ v ∈ T, y v := fun T => prod_nonneg fun v _ => hy v
  have Z0 : 0 < Z := by
    obtain ⟨T, hT⟩ : ∃ T, μ T ≠ 0 := by
      by_contra h
      push Not at h
      have := hμ.sum
      simp [h] at this
    exact sum_pos' (fun T _ => p0 T)
      ⟨T, full T hT, lt_of_le_of_ne (p0 T) (Ne.symm (prod_ne_zero_iff.mpr (pos T hT)))⟩
  have step : ∀ T, negMulLog (μ T) ≤ -(μ T * ∑ v, log (y v) * ind T v) + μ T * log Z +
      ((if T ∈ fullSets K row then (∏ v ∈ T, y v) / Z else 0) - μ T) := by
    intro T
    by_cases hT : μ T = 0
    · rw [hT]
      simp only [negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
      split_ifs
      exacts [div_nonneg (p0 T) Z0.le, le_rfl]
    · have hpr := prod_ne_zero_iff.mpr (pos T hT)
      rw [ite_eq_left (full T hT)]
      refine (negMulLog_le (hμ.nonneg T) (div_nonneg (p0 T) Z0.le) fun h =>
        absurd h (div_ne_zero hpr Z0.ne')).trans (le_of_eq ?_)
      rw [log_div hpr Z0.ne', log_prod (pos T hT)]
      have h4 : ∑ v, log (y v) * ind T v = ∑ v ∈ T, log (y v) := by simp [ind]
      rw [h4]
      ring
  have h4 := sum_le_sum fun T (_ : T ∈ univ) => step T
  have h5 := hμ.sum_marg (fun v => log (y v)) univ
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hμ.sum, ← h5,
    ← sum_filter, filter_univ_mem, ← sum_div, ← hZ, div_self Z0.ne'] at h4
  change ent μ ≤ _ at h4
  have h6 : ∑ v, x v * log (y v) = ∑ v, log (y v) * x v := sum_congr rfl fun v _ => mul_comm _ _
  linarith

end General

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)} {m w : (Σ r, L r) → ℝ}

/-- **Weights.** -/
theorem perfect_weights (hK : Perfect (rowGraph G)) (h0 : ∀ v, 0 ≤ m v)
    (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ j with j ≠ v.1, massIn m G v j ≤ 1)
    (hw : ∀ v, 0 < w v) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) - (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 +
      (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6) *
        ∏ v, w v ^ (m v / 2) ≤
      ∑ f ∈ transversals G, ∏ r, m ⟨r, f r⟩ * w ⟨r, f r⟩ := by
  have hrow : ∀ u v : Σ r, L r, u ≠ v → u.1 = v.1 → (rowGraph G).Adj u v :=
    fun u v huv h => rowGraph_adj.mpr (Or.inr ⟨huv, h⟩)
  have hx : ∀ v, 0 ≤ m v / 2 := fun v => div_nonneg (h0 v) zero_le_two
  have r1 : ∀ r, ∑ v : Σ r, L r with v.1 = r, m v / 2 = 1 := fun r => by
    rw [sum_filter, Fintype.sum_sigma, sum_eq_single r]
    · simp only [ite_true]
      rw [← sum_div, h1, div_self two_ne_zero]
    · exact fun i _ hi => sum_eq_zero fun a _ => ite_eq_right hi
    · exact fun h => absurd (mem_univ _) h
  have l1 : ∀ u, ∑ v, (if Conf (rowGraph G) Sigma.fst u v then m v / 2 else 0) ≤ 1 / 2 :=
    fun u => by
    have h2 := sum_conf (G := G) (m := m) u fun _ => 1 / 2
    simp only [mul_one_div, ← sum_div] at h2
    rw [h2]
    linarith [load u]
  have hp := poly_of_load hx r1 l1
  obtain ⟨μ, hμ⟩ := exists_isMaxLaw hK hp
  have h2 := entropy_sub_bethe_le hrow r1 hp l1
  have h3 : (∑ v, ∑ u, if Conf (rowGraph G) Sigma.fst v u then m v / 2 * (m u / 2) *
      (4 / 3 * (1 + localLoad (rowGraph G) Sigma.fst (fun v => m v / 2) v u.1)) else 0) =
        (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 -
          (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6 := by
    rw [sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h4 := sum_conf (G := G) (m := m) v fun j => m v / 3 * (1 + massIn m G v j / 2)
    calc _ = ∑ u, (if Conf (rowGraph G) Sigma.fst v u then
          m u * (m v / 3 * (1 + massIn m G v u.1 / 2)) else 0) := by
          refine sum_congr rfl fun u _ => ?_
          split_ifs with h5
          · rw [localLoad_eq (conf_iff.mp h5).2.symm]; ring
          · rfl
      _ = _ := by
          rw [h4, mul_sum, mul_sum, sum_div, sum_div, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
  have h4 := bethe_le_entMax hK hp
  rw [entMax_eq hμ] at h4
  have h5 := ent_add_le_log (y := fun v => m v / 2 * w v) hrow r1 hμ.1
    (fun v => mul_nonneg (hx v) (hw v).le) fun v h => mul_ne_zero h (hw v).ne'
  rw [h3] at h2
  set E := (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 -
    (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6 with hE
  have h6 : ∑ v, m v / 2 * log (m v / 2 * w v) =
      -∑ v, negMulLog (m v / 2) + ∑ v, m v / 2 * log (w v) := by
    rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : m v / 2 = 0
    · rw [h]; simp
    · rw [log_mul h (hw v).ne']; unfold negMulLog; ring
  have h7 : ∑ v, m v / 2 * log (w v) = log (∏ v, w v ^ (m v / 2)) := by
    rw [log_prod fun v _ => (rpow_pos_of_pos (hw v) _).ne']
    exact sum_congr rfl fun v _ => (log_rpow (hw v) _).symm
  have W0 : 0 < ∏ v, w v ^ (m v / 2) := prod_pos fun v _ => rpow_pos_of_pos (hw v) _
  set Z := ∑ T ∈ fullSets (rowGraph G) Sigma.fst, ∏ v ∈ T, m v / 2 * w v with hZ
  have h8 : -(E * log 2) + log (∏ v, w v ^ (m v / 2)) ≤ log Z := by
    rw [h6, h7] at h5
    linarith
  have Z0 : 0 < Z := by
    obtain ⟨T, hT⟩ : ∃ T, μ T ≠ 0 := by
      by_contra h
      push Not at h
      have := hμ.1.sum
      simp [h] at this
    exact pos_of_law hrow r1 hμ.1 (fun v => mul_nonneg (hx v) (hw v).le)
      (fun v h => mul_ne_zero h (hw v).ne') hT
  have h9 : (2 : ℝ) ^ (-E) * ∏ v, w v ^ (m v / 2) ≤ Z := by
    rw [← exp_log Z0, ← exp_log W0, rpow_def_of_pos two_pos, ← exp_add]
    refine exp_le_exp.mpr ?_
    linarith
  have h10 : ∑ f ∈ transversals G, ∏ r, m ⟨r, f r⟩ * w ⟨r, f r⟩ = 2 ^ Fintype.card R * Z := by
    rw [hZ, sum_fullSets, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by ring
  rw [h10, sub_add, ← hE, sub_eq_add_neg, rpow_add two_pos, rpow_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left h9 (by positivity)

end WeightedClasses
