module

public import AverageDegree.Halving

/-!
# The count under an average-degree condition

The constants are chosen in this order: `x < c`, a bound `M` on the degrees after trimming, the
number `K` of batches, the slack of the induction, the sample size `m`, and `δ`.
-/

namespace AverageDegree
open Finset Real Filter Topology Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

/-- `rate c = ∫₀¹ log (c - x) dx`. -/
def rate (c : ℝ) : ℝ := c * log c - (c - 1) * log (c - 1) - 1

/-- A primitive of `log`. -/
def prim (u : ℝ) : ℝ := u * log u - u

theorem rate_eq (c : ℝ) : rate c = prim c - prim (c - 1) := by unfold rate prim; ring

theorem prim_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : prim u - prim v ≤ (u - v) * log u := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hv)) hv.le
  rw [log_div hu.ne' hv.ne', mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hv.ne'] at h
  unfold prim; linarith

theorem continuousAt_prim {u : ℝ} (hu : 0 < u) : ContinuousAt prim u :=
  (continuousAt_id.mul (continuousAt_log hu.ne')).sub continuousAt_id

theorem continuousAt_rate {c : ℝ} (hc : 1 < c) : ContinuousAt rate c := by
  have : rate = fun c => prim c - prim (c - 1) := funext rate_eq
  rw [this]
  refine (continuousAt_prim (by linarith)).sub ?_
  exact ContinuousAt.comp (g := prim) (f := fun c : ℝ => c - 1)
    (continuousAt_prim (by linarith)) (by fun_prop)

theorem le_logSum {b h x : ℝ} (hb : 0 < b) (k : ℕ) (hx : 0 < x - k * b) :
    prim x - prim (x - k * b) ≤ b * (logSum b h k x + k * h) := by
  have hj (j : ℕ) (hj : j ≤ k) : 0 < x - j * b := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hj
    nlinarith
  calc prim x - prim (x - k * b)
      = ∑ j ∈ range k, (prim (x - j * b) - prim (x - (j + 1 : ℕ) * b)) := by
        rw [sum_range_sub' fun j : ℕ => prim (x - j * b)]; simp
    _ ≤ ∑ j ∈ range k, b * log (x - j * b) := sum_le_sum fun j hjk => by
        have hjk := mem_range.mp hjk
        refine (prim_sub_le (hj j hjk.le) (hj (j + 1) hjk)).trans_eq ?_
        push_cast; ring
    _ = _ := by
        rw [logSum, sum_sub_distrib, ← mul_sum]; simp

/-- The choice of the number of batches. -/
theorem exists_batches {x M ε : ℝ} (hx : 1 < x) (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ (K : ℕ) (b h : ℝ), 0 < K ∧ Claim (1 / K) b h M K x ∧ rate x - ε ≤ logSum b h K x / K := by
  -- `g = K * b` slightly above `1`
  have h1 : Tendsto (fun g => (prim x - prim (x - g)) / g) (𝓝 1) (𝓝 (rate x)) := by
    have : ContinuousAt (fun g => (prim x - prim (x - g)) / g) 1 := by
      refine ContinuousAt.div (continuousAt_const.sub (ContinuousAt.comp (g := prim)
        (f := fun g : ℝ => x - g) ?_ (by fun_prop))) continuousAt_id one_ne_zero
      exact continuousAt_prim (by linarith)
    have h := this.tendsto
    rwa [div_one, ← rate_eq] at h
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (h1.eventually (lt_mem_nhds (show rate x - ε / 2 < rate x by linarith)))
  set g := 1 + min (r / 2) ((x - 1) / 2) with hg
  have hm0 : 0 < min (r / 2) ((x - 1) / 2) := lt_min (by positivity) (by linarith)
  have hg1 : 1 < g := by linarith
  have hgx : g < x := by linarith [min_le_right (r / 2) ((x - 1) / 2)]
  have hgr := hr' (y := g) (by
    rw [dist_eq, hg, add_sub_cancel_left, abs_of_pos hm0]
    linarith [min_le_left (r / 2) ((x - 1) / 2)])
  obtain ⟨h₂, hh0, -, hh⟩ := exists_small_exp (C := 1) (show 0 < (g - 1) / 2 by linarith)
  set h := min h₂ (min 1 (ε / 2)) with hhdef
  have h0 : 0 < h := by positivity
  have hle1 : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hlee : h ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hexp : exp h < g := by
    have := exp_le_exp.mpr (show h ≤ h₂ from min_le_left _ _)
    linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (256 * M / ((x - g) * h)))
  obtain ⟨hK1, hK2⟩ := max_le_iff.mp hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hxg : 0 < x - g := by linarith
  have hKg : K * (g / K) = g := by field_simp
  refine ⟨K, g / K, h, by exact_mod_cast hK0, claim (a := x - g) hxg (by positivity) hM h0 hle1
    ?_ ?_ K x (by rw [hKg]; linarith), ?_⟩
  · rw [one_div, inv_mul_eq_div]; exact div_lt_div_of_pos_right hexp hK0
  · rw [div_le_iff₀ (by positivity)] at hK2 ⊢
    rw [mul_one_div, div_le_iff₀ hK0]; linarith
  · have h3 := le_logSum (h := h) (x := x) (b := g / K) (by positivity) K (by rw [hKg]; exact hxg)
    rw [hKg] at h3
    have h4 : (prim x - prim (x - g)) / g ≤ logSum (g / K) h K x / K + h := by
      rw [div_le_iff₀ (by linarith)]
      refine h3.trans_eq ?_
      field_simp
    linarith

/-- Remove the labels of largest degree in every row. -/
theorem trim {ι : Type} [Fintype ι] {r : ℕ} (G : SimpleGraph (ι × Fin r)) (hrow : RowFree G)
    {M d : ℝ} (hM : 1 ≤ M) (hd : 0 < d) (hr : 0 < r)
    (hsum : ∀ i, ∑ y, (deg G (i, y) : ℝ) ≤ d * r) :
    ∃ (s : ℕ) (H : SimpleGraph (ι × Fin s)), (1 - 1 / M) * r ≤ s ∧ RowFree H ∧
      (∀ v, (deg H v : ℝ) ≤ M * d) ∧
      (∀ ℓ : ℝ, (∀ v j, (ldeg G v j : ℝ) ≤ ℓ) → ∀ v j, (ldeg H v j : ℝ) ≤ ℓ) ∧
      (∀ i, ∑ y, (deg H (i, y) : ℝ) ≤ d * s) ∧ count H ≤ count G := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hM0 : 0 < M := by linarith
  set u := ⌊(r : ℝ) / M⌋₊
  have hu : (u : ℝ) ≤ r / M := Nat.floor_le (by positivity)
  have hur : u ≤ r := by
    have : (u : ℝ) ≤ r := hu.trans (div_le_self hrR.le hM)
    exact_mod_cast this
  have hs : ((r - u : ℕ) : ℝ) = r - u := Nat.cast_sub hur
  -- few labels have large degree
  have hbig (i : ι) : #{y | ⌊M * d⌋₊ + 1 ≤ deg G (i, y)} ≤ u := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hM0]
    have h1 : (#{y | ⌊M * d⌋₊ + 1 ≤ deg G (i, y)} : ℝ) * (M * d) ≤ ∑ y, (deg G (i, y) : ℝ) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun y hy => ?_).trans
        (sum_le_univ_sum_of_nonneg fun y => Nat.cast_nonneg (deg G (i, y)))
      have h2 := (Nat.lt_floor_add_one (M * d)).le
      refine h2.trans ?_
      exact_mod_cast (mem_filter.mp hy).2
    have h2 := h1.trans (hsum i)
    refine le_of_mul_le_mul_right ?_ hd
    linarith
  choose S _ hSc hSs hSl using fun i : ι => exists_survivors (fun y => deg G (i, y))
    (Δ := Fintype.card (ι × Fin r)) (fun y => card_le_univ _) ∅ (θ := u / r) (e := 0)
    (div_le_one_of_le₀ (by exact_mod_cast hur) hrR.le)
    (fun h _ => by simp; positivity) (m := r - u) (by
      rw [hs, Fintype.card_fin, sub_zero, sub_mul, one_mul, div_mul_cancel₀ _ hrR.ne'])
  let e : ι → Fin (r - u) → Fin r := fun i x => ((S i).equivFinOfCardEq (hSc i)).symm x
  have he (i) : Function.Injective (e i) := Subtype.val_injective.comp (Equiv.injective _)
  have heS (i x) : e i x ∈ S i := (((S i).equivFinOfCardEq (hSc i)).symm x).2
  let H : SimpleGraph (ι × Fin (r - u)) := G.comap fun v => (v.1, e v.1 v.2)
  have hdeg (v) : deg H v ≤ deg G (v.1, e v.1 v.2) := by
    refine card_le_card_of_injOn (fun w => (w.1, e w.1 w.2)) (fun w hw => ?_) ?_
    · simpa [H] using hw
    · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [he i h]
  have hsmall (i) (y) (hy : y ∈ S i) : deg G (i, y) ≤ ⌊M * d⌋₊ := by
    have h1 := hSl i (⌊M * d⌋₊ + 1)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun y => deg G (i, y) < ⌊M * d⌋₊ + 1)
    simp only [not_lt] at h2
    rw [card_univ, Fintype.card_fin] at h2
    have h3 := hbig i
    rw [compl_empty, min_eq_left (by omega)] at h1
    have h4 := (filter_card_eq (le_antisymm (card_filter_le _ _) (by rw [hSc]; exact h1))) y hy
    omega
  refine ⟨r - u, H, ?_, fun a b hab => hrow _ _ hab, fun v => ?_, fun ℓ hℓ v j => ?_,
    fun i => ?_, ?_⟩
  · rw [hs]
    have : (1 - 1 / M) * r = r - r / M := by ring
    linarith
  · have h1 := (hdeg v).trans (hsmall _ _ (heS _ _))
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  · refine le_trans (Nat.cast_le.mpr ?_) (hℓ (v.1, e v.1 v.2) j)
    exact card_le_card_of_injOn (e j) (fun y hy => by simpa [H] using hy) (he j).injOn
  · have a1 : ∑ x, (deg G (i, e i x) : ℝ) = ∑ y ∈ S i, (deg G (i, y) : ℝ) := by
      rw [← sum_coe_sort (S i)]
      exact Equiv.sum_comp ((S i).equivFinOfCardEq (hSc i)).symm
        (fun y : S i => (deg G (i, y.1) : ℝ))
    calc ∑ x, (deg H (i, x) : ℝ) ≤ ∑ x, (deg G (i, e i x) : ℝ) :=
          sum_le_sum fun x _ => Nat.cast_le.mpr (hdeg (i, x))
      _ ≤ (1 - u / r) * ∑ y, (deg G (i, y) : ℝ) := a1.trans_le (hSs i)
      _ ≤ (1 - u / r) * (d * r) := mul_le_mul_of_nonneg_left (hsum i)
          (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hur) hrR.le))
      _ = _ := by rw [hs]; field_simp
  · refine card_le_card_of_injOn (fun f i => e i (f i)) (fun f hf => ?_) fun f _ f' _ h =>
      funext fun i => he i (congrFun h i)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩

theorem average_degree {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (r : ℕ) (d : ℝ) (G : SimpleGraph (ι × Fin r)), 0 < d →
      (c - δ) * d ≤ r → RowFree G → (∀ v j, (ldeg G v j : ℝ) ≤ δ * d) →
      (∀ i, ∑ y, (deg G (i, y) : ℝ) ≤ d * r) →
      (d * exp (rate c - ε)) ^ Fintype.card ι ≤ count G := by
  -- `x` slightly below `c`
  obtain ⟨x, hx1, hxc, hxr⟩ : ∃ x, 1 < x ∧ x < c ∧ rate c - ε / 4 ≤ rate x := by
    have h1 := (continuousAt_rate hc).eventually
      (lt_mem_nhds (show rate c - ε / 4 < rate c by linarith))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp h1
    have hm0 : 0 < min (r / 2) ((c - 1) / 2) := lt_min (by positivity) (by linarith)
    refine ⟨c - min (r / 2) ((c - 1) / 2), ?_, by linarith, (hr' ?_).le⟩
    · linarith [min_le_right (r / 2) ((c - 1) / 2)]
    · rw [dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm0]
      linarith [min_le_left (r / 2) ((c - 1) / 2)]
  have hx0 : 0 < x := by linarith
  -- the degree bound after trimming
  set c' := (c + x) / 2
  have hc' : x < c' := by simp only [c']; linarith
  have hc'0 : 0 < c' := by linarith
  set M := c' / (c' - x)
  have hM : 1 ≤ M := by rw [one_le_div (by linarith)]; linarith
  have hMc : (1 - 1 / M) * c' = x := by simp only [M, one_div_div]; field_simp; ring
  have hMx : 0 ≤ 1 - 1 / M := sub_nonneg.mpr (div_le_one_of_le₀ hM (by linarith))
  obtain ⟨K, b, h, hK, hclaim, hlog⟩ := exists_batches hx1 hM (show 0 < ε / 4 by positivity)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨η, hη, D₀, hD₀⟩ := hclaim (ε / 4) (by positivity)
  obtain ⟨m₀, hm₀, hdown⟩ := sample_down (M := M + 7) (by linarith)
  -- the sample size
  have t1 : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ev1 := tendsto_err.eventually (gt_mem_nhds (show 0 < min 1 (η / (14 * x)) by positivity))
  have ev2 : ∀ᶠ m : ℕ in atTop, 8 * err m * m ≤ ((m : ℝ) / x) ^ (7 / 8 : ℝ) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp t1
    filter_upwards [h1.eventually_ge_atTop (8 * x ^ (7 / 8 : ℝ)), eventually_gt_atTop 0]
      with m hm hm0
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [div_rpow hmR.le hx0.le, le_div_iff₀ (by positivity)]
    have e1 : err m * m = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [err]; nth_rw 2 [← rpow_one (m : ℝ)]
      rw [← rpow_add hmR]; norm_num
    have e2 : (m : ℝ) ^ (7 / 8 : ℝ) = m ^ (3 / 4 : ℝ) * m ^ (1 / 8 : ℝ) := by
      rw [← rpow_add hmR]; norm_num
    rw [mul_assoc 8, e1, e2]
    nlinarith [rpow_pos_of_pos hmR (3 / 4 : ℝ)]
  obtain ⟨m, hmm₀, hme, hm2, hmD, hmx, hmε⟩ := (((eventually_ge_atTop m₀).and
    (ev1.and (ev2.and ((t1.eventually_ge_atTop (D₀ * x)).and
      ((t1.eventually_ge_atTop (x ^ 2)).and (t1.eventually_ge_atTop (12 / ε)))))))).exists
  obtain ⟨hme1, hmeη⟩ := lt_min_iff.mp hme
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hem := err_pos hm0
  refine ⟨min ((c - x) / 2) (err m), lt_min (by linarith) hem, ?_⟩
  intro ι _ r d G hd hr hrow hl hsum
  have hδ1 := min_le_left ((c - x) / 2) (err m)
  have hδ2 := min_le_right ((c - x) / 2) (err m)
  have hr' : c' * d ≤ r := le_trans (by gcongr; simp only [c']; linarith) hr
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr'
    exact_mod_cast this
  obtain ⟨s, H, hs, hHrow, hHdeg, hHl, hHsum, hcount⟩ := trim G hrow hM hd hr0 hsum
  have hsd : x * d ≤ s := by
    refine le_trans ?_ hs
    rw [← hMc, mul_assoc]; gcongr
  have hsR : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hsd
  have hds : d ≤ 1 / x * s := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hx0]; linarith
  set Q := (((m : ℝ) / x) * exp (logSum b h K x / K - ε / 4)) ^ Fintype.card ι
  have hx1' : 1 / x ≤ 1 := div_le_one_of_le₀ hx1.le hx0.le
  have hMx1 : M * (1 / x) ≤ M := mul_le_of_le_one_right (by linarith) hx1'
  rw [lt_div_iff₀ (by positivity)] at hmeη
  have hmxe (u : ℝ) : (1 / x + u) * m = (1 + u * x) * (m / x) := by field_simp
  have key := hdown m hmm₀ s (by exact_mod_cast hsR) ι H hHrow (M * (1 / x)) (err m) (1 / x) Q
    (by linarith)
    (fun v => (hHdeg v).trans (by rw [mul_assoc]; gcongr))
    (fun v j => (hHl _ hl v j).trans (by
      have : d ≤ s := hds.trans (mul_le_of_le_one_left hsR.le hx1')
      gcongr))
    (fun i => (hHsum i).trans (by gcongr)) (by positivity) (fun G' hrow' h₁ h₂ h₃ => by
      refine hD₀ (m / x) (by rw [ge_iff_le, le_div_iff₀ hx0]; exact hmD) ι m G' hrow'
        (fun h => absurd h hK.ne') ?_ ?_ (fun v => (h₁ v).trans ?_) (fun v j => (h₂ v j).trans ?_)
        (fun i => (h₃ i).trans ?_)
      · rw [sub_mul, mul_div_cancel₀ _ hx0.ne']
        linarith [show 0 ≤ η * (m / x) by positivity]
      · rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      · rw [mul_one_div_cancel hKR.ne']
        have e1 : (M * (1 / x) + 7 * err m) * m = (M + 7 * err m * x) * (m / x) := by field_simp
        rw [e1]
        gcongr
        nlinarith
      · refine le_trans (le_of_eq ?_) hm2; ring
      · rw [mul_one_div_cancel hKR.ne', hmxe]
        gcongr
        linarith)
  refine le_trans ?_ (key.trans (Nat.cast_le.mpr hcount))
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have e1 : exp (-(3 / (m : ℝ))) * (s / m) * (m / x * exp (logSum b h K x / K - ε / 4)) =
      1 / x * s * exp (-(3 / (m : ℝ)) + (logSum b h K x / K - ε / 4)) := by
    rw [exp_add]; field_simp
  rw [e1]
  have e2 : 3 / (m : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hmε
    rw [div_le_iff₀ hmR]; linarith
  gcongr
  linarith

end
end AverageDegree
