module

public import PerfectRows.Series
public import UnusedClasses.Count

/-!
# Independent transversals if the conflict graph is perfect

`rowGraph G` is the graph `G` with every row made a clique. If it is perfect, the entropy inequality
gives a lower bound for the weight of all independent transversals (`exp_le_sum`), and from it the
bounds for masses (`perfect_masses`) and for graphs with `2 * d` labels in every row.
-/

@[expose] public noncomputable section
open Finset Real
open UnusedClasses (transversals)
open scoped Classical
namespace PerfectRows

section General

variable {V ι : Type*} [Fintype V] [Fintype ι] {K : SimpleGraph V} {row : V → ι} {x : V → ℝ}

/-- Independent sets that meet every row. -/
def fullSets (K : SimpleGraph V) (row : V → ι) : Finset (Finset V) :=
  {T | Indep K T ∧ ∀ r, ∃ v ∈ T, row v = r}

omit [Fintype ι] in
theorem isClique_row (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v) (r : ι) :
    K.IsClique ((univ.filter fun v => row v = r : Finset V) : Set V) := fun a ha b hb hab => by
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  exact hrow a b hab (ha.trans hb.symm)

omit [Fintype ι] in
/-- The weights are in the polytope if all loads are at most `1 / 2`. -/
theorem poly_of_load (hx : ∀ v, 0 ≤ x v) (h1 : ∀ r, ∑ v with row v = r, x v = 1)
    (load : ∀ u, ∑ w, (if Conf K row u w then x w else 0) ≤ 1 / 2) : Poly K x := by
  refine ⟨hx, fun A hA => ?_⟩
  by_cases h : ∃ u ∈ A, ∃ v ∈ A, row u ≠ row v
  · obtain ⟨u, hu, v, hv, huv⟩ := h
    have part : ∀ w ∈ A, ∀ B ⊆ A, (∀ z ∈ B, row z ≠ row w) → ∑ z ∈ B, x z ≤ 1 / 2 := by
      intro w hw B hB h2
      refine le_trans ?_ (load w)
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hx z
      rw [mem_filter]
      exact ⟨mem_univ z, hA hw (hB hz) fun h3 => h2 z hz (h3 ▸ rfl), (h2 z hz).symm⟩
    have h2 := part u hu {z ∈ A | row z ≠ row u} (filter_subset _ _)
      fun z hz => (mem_filter.mp hz).2
    have h3 := part v hv {z ∈ A | ¬row z ≠ row u} (filter_subset _ _) fun z hz => by
      rw [not_not.mp (mem_filter.mp hz).2]; exact huv
    have h4 := sum_filter_add_sum_filter_not A (fun z => row z ≠ row u) x
    linarith
  · push Not at h
    rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    rw [← h1 (row u)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun v hv => mem_filter.mpr ⟨mem_univ v, h v hv u hu⟩) fun z _ _ => hx z

/-- **The lower bound.** -/
theorem exp_le_sum (hK : Perfect K) (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (hx : ∀ v, 0 ≤ x v) (h1 : ∀ r, ∑ v with row v = r, x v = 1)
    (load : ∀ u, ∑ w, (if Conf K row u w then x w else 0) ≤ 1 / 2) :
    exp (-((∑ v, ∑ u, if Conf K row v u then
      x v * x u * (4 / 3 * (1 + localLoad K row x v (row u))) else 0) * log 2)) ≤
        ∑ T ∈ fullSets K row, ∏ v ∈ T, x v := by
  have hp := poly_of_load hx h1 load
  obtain ⟨μ, hμ⟩ := exists_isMaxLaw hK hp
  have h2 := entropy_sub_bethe_le hrow h1 hp load
  have h3 := bethe_le_entMax hK hp
  rw [entMax_eq hμ] at h3
  have full : ∀ T, μ T ≠ 0 → T ∈ fullSets K row := by
    intro T hT
    have hI : Indep K T := by
      by_contra h; exact hT (hμ.1.indep T h)
    refine mem_filter.mpr ⟨mem_univ T, hI, fun r => ?_⟩
    have h4 := hμ.1.sum_marg (fun _ => 1) {v | row v = r}
    simp only [one_mul, h1] at h4
    have h5 : ∑ T, μ T * (1 - ∑ v with row v = r, ind T v) = 0 := by
      simp only [mul_sub, mul_one]
      rw [sum_sub_distrib, hμ.1.sum, ← h4, sub_self]
    have h6 := (sum_eq_zero_iff_of_nonneg fun T _ => by
      by_cases hT : Indep K T
      · exact mul_nonneg (hμ.1.nonneg T) (sub_nonneg.mpr (sum_ind_le hT (isClique_row hrow r)))
      · rw [hμ.1.indep T hT, zero_mul]).mp h5 T (mem_univ T)
    have h7 := (mul_eq_zero.mp h6).resolve_left hT
    by_contra h8
    push Not at h8
    rw [sum_eq_zero fun v hv => ?_] at h7
    · norm_num at h7
    · unfold ind
      exact ite_eq_right fun h9 => h8 v h9 (mem_filter.mp hv).2
  have pos : ∀ T, μ T ≠ 0 → ∀ v ∈ T, x v ≠ 0 := by
    intro T hT v hv h4
    have h5 := hμ.1.marg v
    rw [h4] at h5
    have h6 := (sum_eq_zero_iff_of_nonneg fun T _ =>
      mul_nonneg (hμ.1.nonneg T) (ind_nonneg T v)).mp h5 T (mem_univ T)
    simp only [ind, hv, ite_true, mul_one] at h6
    exact hT h6
  set Z := ∑ T ∈ fullSets K row, ∏ v ∈ T, x v with hZ
  have p0 : ∀ T : Finset V, 0 ≤ ∏ v ∈ T, x v := fun T => prod_nonneg fun v _ => hx v
  have Z0 : 0 < Z := by
    obtain ⟨T, hT⟩ : ∃ T, μ T ≠ 0 := by
      by_contra h
      push Not at h
      have := hμ.1.sum
      simp [h] at this
    exact sum_pos' (fun T _ => p0 T)
      ⟨T, full T hT, lt_of_le_of_ne (p0 T) (Ne.symm (prod_ne_zero_iff.mpr (pos T hT)))⟩
  have step : ∀ T, negMulLog (μ T) ≤ -(μ T * ∑ v, log (x v) * ind T v) + μ T * log Z +
      ((if T ∈ fullSets K row then (∏ v ∈ T, x v) / Z else 0) - μ T) := by
    intro T
    by_cases hT : μ T = 0
    · rw [hT]
      simp only [negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
      split_ifs
      exacts [div_nonneg (p0 T) Z0.le, le_rfl]
    · have hpr := prod_ne_zero_iff.mpr (pos T hT)
      rw [ite_eq_left (full T hT)]
      refine (negMulLog_le (hμ.1.nonneg T) (div_nonneg (p0 T) Z0.le) fun h =>
        absurd h (div_ne_zero hpr Z0.ne')).trans (le_of_eq ?_)
      rw [log_div hpr Z0.ne', log_prod (pos T hT)]
      have h4 : ∑ v, log (x v) * ind T v = ∑ v ∈ T, log (x v) := by simp [ind]
      rw [h4]
      ring
  have h4 := sum_le_sum fun T (_ : T ∈ univ) => step T
  have h5 := hμ.1.sum_marg (fun v => log (x v)) univ
  have h6 : ∑ v, negMulLog (x v) = -∑ v, log (x v) * x v := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun v _ => by unfold negMulLog; ring
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hμ.1.sum, ← h5,
    ← sum_filter, filter_univ_mem, ← sum_div, ← hZ, div_self Z0.ne'] at h4
  change ent μ ≤ _ at h4
  rw [← le_log_iff_exp_le Z0]
  linarith

end General

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The graph `G` with every row made a clique. -/
def rowGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph (Σ r, L r) :=
  G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1

variable {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem rowGraph_adj {u v : Σ r, L r} : (rowGraph G).Adj u v ↔ G.Adj u v ∨ u ≠ v ∧ u.1 = v.1 := by
  simp [rowGraph, eq_comm]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conf_iff {u v : Σ r, L r} :
    Conf (rowGraph G) Sigma.fst u v ↔ G.Adj u v ∧ u.1 ≠ v.1 := by
  rw [Conf, rowGraph_adj]
  tauto

theorem sum_fullSets (x : (Σ r, L r) → ℝ) :
    ∑ T ∈ fullSets (rowGraph G) Sigma.fst, ∏ v ∈ T, x v =
      ∑ f ∈ transversals G, ∏ r, x ⟨r, f r⟩ := by
  symm
  refine sum_bij (fun f _ => univ.sigma fun r => {f r}) (fun f hf => ?_) (fun f _ g _ h => ?_)
    (fun T hT => ?_) fun f _ => ?_
  · rw [transversals, mem_filter] at hf
    refine mem_filter.mpr ⟨mem_univ _, fun u hu v hv h => ?_, fun r => ⟨⟨r, f r⟩, by simp, rfl⟩⟩
    simp only [mem_sigma, mem_univ, true_and, mem_singleton] at hu hv
    obtain ⟨i, a⟩ := u
    obtain ⟨j, b⟩ := v
    dsimp only at hu hv
    subst hu hv
    by_cases hij : i = j
    · subst hij; exact h.ne rfl
    · rcases rowGraph_adj.mp h with h | h
      exacts [hf.2 i j hij h, hij h.2]
  · ext r
    have h2 : (⟨r, f r⟩ : Σ r, L r) ∈ univ.sigma fun r => {g r} := h ▸ by simp
    simpa using h2
  · obtain ⟨hI, hf⟩ := (mem_filter.mp hT).2
    have h2 : ∀ r, ∃ a, (⟨r, a⟩ : Σ r, L r) ∈ T := fun r => by
      obtain ⟨⟨r', a⟩, h, rfl⟩ := hf r
      exact ⟨a, h⟩
    choose f hf using h2
    refine ⟨f, mem_filter.mpr ⟨mem_univ f, fun i j _ h =>
      hI _ (hf i) _ (hf j) (rowGraph_adj.mpr (Or.inl h))⟩, ?_⟩
    ext ⟨r, a⟩
    simp only [mem_sigma, mem_univ, true_and, mem_singleton]
    constructor
    · rintro rfl; exact hf r
    · intro h
      by_contra hne
      exact hI _ h _ (hf r) (rowGraph_adj.mpr (Or.inr ⟨fun h => hne (by simpa using h), rfl⟩))
  · simp [prod_sigma]

/-- The mass of the neighbours of `v` in row `j`. -/
def massIn (m : (Σ r, L r) → ℝ) (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (j : R) : ℝ :=
  ∑ a, if G.Adj v ⟨j, a⟩ then m ⟨j, a⟩ else 0

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem localLoad_eq [Fintype R] [∀ r, Fintype (L r)] {v : Σ r, L r} {j : R} (hj : j ≠ v.1) :
    localLoad (rowGraph G) Sigma.fst (fun v => m v / 2) v j = massIn m G v j / 2 := by
  rw [localLoad, Fintype.sum_sigma, sum_eq_single j, massIn, sum_div]
  · refine sum_congr rfl fun a _ => ?_
    simp only [conf_iff, and_true, ne_eq, hj.symm, not_false_eq_true]
    split_ifs <;> simp
  · exact fun i _ hi => sum_eq_zero fun a _ => ite_eq_right fun h => hi h.2
  · exact fun h => absurd (mem_univ _) h

/-- Sums over the conflicts of `v`, row by row. -/
theorem sum_conf (v : Σ r, L r) (g : R → ℝ) :
    ∑ u, (if Conf (rowGraph G) Sigma.fst v u then m u * g u.1 else 0) =
      ∑ j with j ≠ v.1, massIn m G v j * g j := by
  rw [Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≠ v.1
  · rw [ite_eq_left hj, massIn, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [conf_iff, ne_eq, hj.symm, not_false_eq_true, and_true]
    split_ifs <;> simp
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun a _ => ite_eq_right fun h => (conf_iff.mp h).2 (not_not.mp hj).symm

/-- **Masses.** Every row has mass `2`, and the conflicts of a label have mass at most `1`. -/
theorem perfect_masses (hK : Perfect (rowGraph G)) (h0 : ∀ v, 0 ≤ m v)
    (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ j with j ≠ v.1, massIn m G v j ≤ 1) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) - (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 +
      (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6) ≤
        ∑ f ∈ transversals G, ∏ r, m ⟨r, f r⟩ := by
  have h := exp_le_sum (x := fun v => m v / 2) (row := Sigma.fst) hK
    (fun u v huv h => rowGraph_adj.mpr (Or.inr ⟨huv, h⟩)) (fun v => div_nonneg (h0 v) zero_le_two)
    (fun r => ?_) fun u => ?_
  · rw [sum_fullSets] at h
    have h2 : ∑ f ∈ transversals G, ∏ r, m ⟨r, f r⟩ =
        2 ^ Fintype.card R * ∑ f ∈ transversals G, ∏ r, m ⟨r, f r⟩ / 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_div_distrib, prod_const, card_univ]
      field_simp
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
    rw [h3] at h
    rw [h2, sub_add, rpow_sub two_pos, rpow_natCast, div_eq_mul_inv, ← rpow_neg zero_le_two,
      rpow_def_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h) (by positivity)
    congr 1
    ring
  · rw [sum_filter, Fintype.sum_sigma, sum_eq_single r]
    · simp only [ite_true]
      rw [← sum_div, h1, div_self two_ne_zero]
    · exact fun i _ hi => sum_eq_zero fun a _ => ite_eq_right hi
    · exact fun h => absurd (mem_univ _) h
  · have h2 := sum_conf (G := G) (m := m) u fun _ => 1 / 2
    simp only [mul_one_div, ← sum_div] at h2
    rw [h2]
    linarith [load u]

/-! ### Graphs -/

variable {d : ℕ}

/-- The number of neighbours of `v` in row `j`. -/
def degIn (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (j : R) : ℕ := #{a : L j | G.Adj v ⟨j, a⟩}

theorem sum_degIn (v : Σ r, L r) :
    ∑ j with j ≠ v.1, degIn G v j = #{u | u.1 ≠ v.1 ∧ G.Adj v u} := by
  rw [card_filter, Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≠ v.1
  · rw [ite_eq_left hj, degIn, card_filter]
    exact sum_congr rfl fun a _ => by simp only [hj, ne_eq, not_false_eq_true, true_and]
  · rw [ite_eq_right hj]
    exact (sum_eq_zero fun a _ => ite_eq_right fun h => hj h.1).symm

omit [Fintype R] in
theorem massIn_eq (v : Σ r, L r) (j : R) :
    massIn (fun _ => 1 / (d : ℝ)) G v j = degIn G v j / d := by
  rw [massIn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, degIn]

theorem perfect_graph (hK : Perfect (rowGraph G)) (hd : 0 < d)
    (rows : ∀ r, Fintype.card (L r) = 2 * d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (2 * d : ℝ) ^ Fintype.card R *
      2 ^ (-((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / 2 / (d : ℝ) ^ 2) +
      (∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j)) / d ^ 3 / 6) ≤
        #(transversals G) := by
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs : ∀ v, ∑ j with j ≠ v.1, massIn (fun _ => 1 / (d : ℝ)) G v j =
      (#{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / d := fun v => by
    simp only [massIn_eq]
    rw [← sum_div, ← sum_degIn]
    push_cast
    rfl
  have h := perfect_masses (m := fun _ => 1 / (d : ℝ)) hK (fun _ => by positivity)
    (fun r => by
      rw [sum_const, card_univ, rows, nsmul_eq_mul]
      push_cast
      field_simp)
    fun v => by
      rw [hs, div_le_one d0]
      exact_mod_cast degree v
  simp only [hs, prod_const, card_univ, sum_const, nsmul_eq_mul] at h
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  have e1 : (∑ v : Σ r, L r, (d : ℝ)⁻¹ * ((#{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / d)) / 2 =
      (∑ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / 2 / (d : ℝ) ^ 2 := by
    push_cast
    simp only [sum_div]
    exact sum_congr rfl fun v _ => by field_simp
  have e2 : (∑ v, (d : ℝ)⁻¹ * ∑ j with j ≠ v.1, massIn (fun _ => (d : ℝ)⁻¹) G v j *
      (1 - massIn (fun _ => (d : ℝ)⁻¹) G v j)) =
      (∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j)) / d ^ 3 := by
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have := massIn_eq (d := d) (G := G) v j
    simp only [one_div] at this
    rw [this]
    field_simp
  rw [e1, e2, sub_eq_add_neg, add_assoc, rpow_add two_pos (Fintype.card R : ℝ), rpow_natCast,
    mul_pow]
  ring

theorem half_edges_le (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    ∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ 2 * Fintype.card R * d ^ 2 := by
  refine (sum_le_sum fun v _ => degree v).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_sigma, smul_eq_mul]
  simp only [rows, sum_const, card_univ, smul_eq_mul]
  ring

theorem slack_nonneg (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (v : Σ r, L r) {j : R}
    (hj : j ≠ v.1) : (0 : ℝ) ≤ degIn G v j * (d - degIn G v j) := by
  have h : degIn G v j ≤ d := by
    refine le_trans ?_ (degree v)
    rw [← sum_degIn]
    exact single_le_sum (f := degIn G v) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have h2 : (degIn G v j : ℝ) ≤ d := by exact_mod_cast h
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h2)

/-- The bound with a number `k` instead of the exponent. -/
theorem perfect_graph_of_le (hK : Perfect (rowGraph G)) (hd : 0 < d)
    (rows : ∀ r, Fintype.card (L r) = 2 * d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {k : ℕ} (hk : (∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / 2 / (d : ℝ) ^ 2 -
      (∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j)) / d ^ 3 / 6 + k ≤
        Fintype.card R) : 2 ^ k * d ^ Fintype.card R ≤ #(transversals G) := by
  have h := perfect_graph hK hd rows degree
  have h2 : (2 : ℝ) ^ (k : ℝ) * d ^ Fintype.card R ≤ #(transversals G) := by
    refine le_trans ?_ h
    rw [mul_pow, mul_right_comm, ← rpow_natCast 2 (Fintype.card R), ← rpow_add two_pos]
    refine mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
    linarith
  rw [rpow_natCast] at h2
  exact_mod_cast h2

theorem pow_le_of_perfect (hK : Perfect (rowGraph G)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases isEmpty_or_nonempty R with hR | hR
    · simp [transversals]
    · simp
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) : ℝ) ≤ 2 * Fintype.card R * d ^ 2 := by
    exact_mod_cast half_edges_le rows degree
  have h2 : (0 : ℝ) ≤ ∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j) :=
    sum_nonneg fun v _ => sum_nonneg fun j hj => slack_nonneg degree v (mem_filter.mp hj).2
  have h3 : ((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) : ℝ) / 2 / (d : ℝ) ^ 2 ≤ Fintype.card R := by
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h4 := div_nonneg (div_nonneg h2 (by positivity : (0 : ℝ) ≤ d ^ 3)) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using perfect_graph_of_le hK hd rows degree (k := 0) (by rw [Nat.cast_zero]; linarith)

theorem two_mul_le_of_edges (hK : Perfect (rowGraph G)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (edges : ∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} + 2 * d ^ 2 ≤ 2 * Fintype.card R * d ^ 2)
    (hd : 0 < d) : 2 * d ^ Fintype.card R ≤ #(transversals G) := by
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) : ℝ) + 2 * d ^ 2 ≤
      2 * Fintype.card R * d ^ 2 := by exact_mod_cast edges
  have h2 : (0 : ℝ) ≤ ∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j) :=
    sum_nonneg fun v _ => sum_nonneg fun j hj => slack_nonneg degree v (mem_filter.mp hj).2
  have h3 : ((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) : ℝ) / 2 / (d : ℝ) ^ 2 ≤
      Fintype.card R - 1 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h4 := div_nonneg (div_nonneg h2 (by positivity : (0 : ℝ) ≤ d ^ 3)) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using perfect_graph_of_le hK hd rows degree (k := 1) (by rw [Nat.cast_one]; linarith)

/-- No label has more than `d / 2` neighbours in one other row. -/
theorem two_mul_le_of_spread {R : Type} [Fintype R] [Nonempty R] {L : R → Type}
    [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)} (hK : Perfect (rowGraph G))
    (rows : ∀ r, Fintype.card (L r) = 2 * d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (spread : ∀ v : Σ r, L r, ∀ j, j ≠ v.1 → 2 * #{a : L j | G.Adj v ⟨j, a⟩} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  by_cases hn : Fintype.card R ≤ 7
  · exact UnusedClasses.simple_graph rows degree univ (by rwa [card_univ])
      fun r hr => absurd (mem_univ r) hr
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow (by omega)]; simp
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set D := ∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} with hD
  have h1 : (D : ℝ) ≤ 2 * Fintype.card R * d ^ 2 := by exact_mod_cast half_edges_le rows degree
  have h2 : (d : ℝ) / 2 * D ≤ ∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j) := by
    rw [hD]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_degIn]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h3 : (2 * degIn G v j : ℝ) ≤ d := by exact_mod_cast spread v j (mem_filter.mp hj).2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h3 : (D : ℝ) / 2 / d ^ 2 / 6 ≤
      (∑ v, ∑ j with j ≠ v.1, (degIn G v j : ℝ) * (d - degIn G v j)) / d ^ 3 / 6 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have h4 : (D : ℝ) / 2 / d ^ 2 ≤ Fintype.card R := by
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h5 : (8 : ℝ) ≤ Fintype.card R := by exact_mod_cast (by omega : 8 ≤ Fintype.card R)
  simpa using perfect_graph_of_le hK hd rows degree (k := 1) (by rw [Nat.cast_one]; linarith)

end PerfectRows
