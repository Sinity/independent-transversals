import EmptyRows.Avoid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparison with the ring, for all strengths

`l` and `u / l` are the eigenvalues of the ring, and a row may stay empty with the weight
`l + u / l - 2`. The quotient of the two sums decreases in `l ≥ 2` and tends to at least `1`.
-/

open Finset Function Filter Topology
open scoped Classical
namespace EmptyRows

variable {R : Type*} {L : R → Type*} [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)]
  {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ} {u l b : ℝ}

/-- In a full system the rows other than `i` have spare capacity or few costs with `i`. -/
theorem full_room (hκ : Cost κ) (hm : Partial κ m) (hfull : ∀ r, mass m r = 2) (i : R)
    (h0 : (univ.erase i).Nonempty) :
    (∑ k ∈ univ.erase i, lk κ m i k) / 2 ≤ room κ m (univ.erase i) ∧
      ∑ k ∈ univ.erase i, lk κ m i k ≤ 2 := by
  set A := (univ : Finset R).erase i with hA
  have hA1 : (1:ℝ) ≤ #A := by exact_mod_cast h0.card_pos
  set cr := ∑ k ∈ A, lk κ m i k with hcr
  have hload (j : R) : ∑ k, lk κ m j k ≤ 2 := by
    have := load_nonneg hκ hm univ j
    rw [hfull] at this
    linarith
  have hcr2 : cr ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun k _ _ => lk_nonneg hκ hm.nonneg i k).trans
      (hload i)
  have hlinks : ∑ j ∈ A, ∑ k ∈ A, lk κ m j k ≤ 2 * #A - cr := by
    have e : ∑ j ∈ A, ∑ k ∈ A, lk κ m j k + cr = ∑ j ∈ A, ∑ k, lk κ m j k := by
      rw [hcr, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_erase_add univ _ (mem_univ i), ← hA, lk_symm hκ i j]
    have := sum_le_sum fun j (_ : j ∈ A) => hload j
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have e1 : ∏ k ∈ A, max (mass m k - 1) 0 = 1 :=
    prod_eq_one fun k _ => by rw [hfull]; norm_num
  have e2 : ∑ k ∈ A, (mass m k - 1) = #A := by
    rw [sum_congr rfl fun k _ => by rw [hfull k], sum_const, nsmul_eq_mul]; norm_num
  refine ⟨?_, hcr2⟩
  rw [room, e1, mul_one, spare, e2]
  exact le_min (by linarith) (le_max_of_le_left (by linarith))

/-- Deleting one row of a full system. -/
theorem full_deletion (h : Par u l b) (hκ : Cost κ) (hm : Partial κ m)
    (hfull : ∀ r, mass m r = 2) (i : R) :
    (l - b + 2 * del l b (Fintype.card R - 1)) * cnt κ u m (fun _ => l + b - 2) (univ.erase i) ≤
      cnt κ u m (fun _ => l + b - 2) univ := by
  have hvac : (fun _ => l + b - 2) = vac l b m := funext fun r => by rw [vac, hfull]; ring
  rw [hvac]
  rcases ((univ : Finset R).erase i).eq_empty_or_nonempty with h0 | h0
  · have hc : Fintype.card R - 1 = 0 := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ i), h0, card_empty]
    have hu : (univ : Finset R) = {i} := by
      rw [← insert_erase (mem_univ i), h0]; rfl
    rw [h0, hu, hc, cnt_empty, cnt_single hκ, vac, hfull, del]
    linarith
  obtain ⟨hroom, hcr2⟩ := full_room hκ hm hfull i h0
  have hcard : #((univ : Finset R).erase i) = Fintype.card R - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hK := cnt_pos hκ h.pos.le h.le hm.nonneg (vac_pos h hm.rows) (univ.erase i)
  have low := row_low hκ (mem_univ i) (good h hκ h0) hm
  rw [hcard, hfull] at low
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
  linarith [mul_le_mul_of_nonneg_left (show 2 ≤ 2 * room κ m (univ.erase i) +
    2 * (2 - ∑ k ∈ univ.erase i, lk κ m i k) by linarith) (del_pos h (Fintype.card R - 1)).le]

theorem cnt_hasDerivAt (hκ : Cost κ) (A : Finset R) (z : ℝ) : ∀ m : (Σ r, L r) → ℝ,
    HasDerivAt (fun z => cnt κ u m (fun _ => z) A)
      (∑ i ∈ A, cnt κ u m (fun _ => z) (A.erase i)) z := by
  induction A using Finset.induction_on with
  | empty => intro m; simpa [cnt_empty] using hasDerivAt_const z (1:ℝ)
  | insert j A hj ih =>
    intro m
    rw [show (fun z => cnt κ u m (fun _ => z) (insert j A)) = fun z =>
      z * cnt κ u m (fun _ => z) A + ∑ a, m ⟨j, a⟩ *
        cnt κ u (hit u (κ ⟨j, a⟩) m) (fun _ => z) A from funext fun z => cnt_insert hκ hj]
    refine (((hasDerivAt_id z).mul (ih m)).add (HasDerivAt.fun_sum fun a _ =>
      (ih (hit u (κ ⟨j, a⟩) m)).const_mul (m ⟨j, a⟩))).congr_deriv ?_
    rw [sum_insert hj, erase_insert hj, one_mul, add_assoc]
    congr 1
    have e (i : R) (hi : i ∈ A) : cnt κ u m (fun _ => z) ((insert j A).erase i) =
        z * cnt κ u m (fun _ => z) (A.erase i) + ∑ a, m ⟨j, a⟩ *
          cnt κ u (hit u (κ ⟨j, a⟩) m) (fun _ => z) (A.erase i) := by
      have hji : j ≠ i := by rintro rfl; exact hj hi
      rw [erase_insert_of_ne hji, cnt_insert hκ (fun h' => hj (mem_of_mem_erase h'))]
    rw [sum_congr rfl e, sum_add_distrib, sum_comm, mul_sum]
    simp only [mul_sum, id]

/-- The value of the ring. -/
noncomputable def ringV (u : ℝ) (n : ℕ) (l : ℝ) : ℝ := l^n + (u/l)^n

/-- The sum for the system as a function of `l`. -/
noncomputable def sys (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (m : (Σ r, L r) → ℝ) (l : ℝ) : ℝ :=
  cnt κ u m (fun _ => l + u/l - 2) univ

theorem par (hu : 0 < u) (hu1 : u ≤ 1) (hl : 2 ≤ l) : Par u l (u/l) :=
  ⟨hu, hu1, hl, div_mul_cancel₀ _ (by linarith)⟩

omit [LinearOrder R] in
theorem ringV_pos (hu : 0 ≤ u) (hl : 0 < l) (n : ℕ) : 0 < ringV u n l := by
  unfold ringV; positivity

theorem sys_hasDerivAt (hκ : Cost κ) (hl : l ≠ 0) : HasDerivAt (sys κ u m)
    ((∑ i, cnt κ u m (fun _ => l + u/l - 2) (univ.erase i)) * (1 - u/l^2)) l := by
  have h1 : HasDerivAt (fun l : ℝ => l + u/l - 2) (1 - u/l^2) l := by
    have := ((hasDerivAt_id l).add ((hasDerivAt_inv hl).const_mul u)).sub_const 2
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  exact (cnt_hasDerivAt hκ univ (l + u/l - 2) m).comp l h1

theorem ringV_hasDerivAt (hl : l ≠ 0) (n : ℕ) : HasDerivAt (ringV u (n+1))
    ((n+1) / l * (l^(n+1) - (u/l)^(n+1))) l := by
  have h1 : HasDerivAt (fun l : ℝ => u/l) (-(u/l)/l) l := by
    have := (hasDerivAt_inv hl).const_mul u
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  have := ((hasDerivAt_id l).pow (n+1)).add (h1.pow (n+1))
  refine this.congr_deriv ?_
  simp only [Nat.add_sub_cancel, id, Nat.cast_add, Nat.cast_one]
  rw [pow_succ l, pow_succ (u/l)]
  field_simp
  ring

/-- The logarithmic derivative of the system is at most that of the ring. -/
theorem deriv_le (hu : 0 < u) (hu1 : u ≤ 1) (hl : 2 ≤ l) (hκ : Cost κ) (hm : Partial κ m)
    (hfull : ∀ r, mass m r = 2) {n : ℕ} (hn : Fintype.card R = n+1) :
    (∑ i, cnt κ u m (fun _ => l + u/l - 2) (univ.erase i)) * (1 - u/l^2) / sys κ u m l ≤
      (n+1) / l * (l^(n+1) - (u/l)^(n+1)) / ringV u (n+1) l := by
  have h := par hu hu1 hl
  have hl0 : 0 < l := by linarith
  set b := u/l with hb
  have hb0 := h.b_pos
  have hz : 0 < l + b - 2 := by linarith
  have hQ : 0 < sys κ u m l := cnt_pos hκ hu.le hu1 hm.nonneg (fun _ => hz) univ
  have hd := del_pos h n
  have hC : 0 < l - b := by linarith [h.b_half]
  have hB : 0 < l - b + 2 * del l b n := by linarith
  have hsum : (∑ i, cnt κ u m (fun _ => l + b - 2) (univ.erase i)) * (l - b + 2 * del l b n) ≤
      (n+1) * sys κ u m l := by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset R)) => full_deletion h hκ hm hfull i
    rw [hn, Nat.add_sub_cancel, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hn] at this
    rw [mul_comm]
    exact_mod_cast this
  have e1 : 1 - u/l^2 = (l-b)/l := by rw [hb]; field_simp
  -- the ring
  have hq : b/l < 1 := by rw [div_lt_one hl0]; linarith
  have hq0 : 0 < b/l := by positivity
  set q := (b/l)^(n+1) with hqd
  have hq1 : q < 1 := pow_lt_one₀ hq0.le hq (by omega)
  have hqp : 0 < q := by positivity
  have hcl := del_closed h n
  rw [← hqd] at hcl
  have hbq : b^(n+1) = q * l^(n+1) := by
    rw [hqd, ← mul_pow, div_mul_cancel₀ _ hl0.ne']
  have e2 : (n+1) / l * (l^(n+1) - b^(n+1)) / ringV u (n+1) l =
      (n+1) / l * ((1-q)/(1+q)) := by
    rw [ringV, ← hb, hbq]
    have : l^(n+1) ≠ 0 := by positivity
    have : 1 + q ≠ 0 := by positivity
    have : l^(n+1) + q*l^(n+1) ≠ 0 := by positivity
    field_simp
  have e3 : (l-b) * (1+q) = (l - b + 2 * del l b n) * (1-q) := by linear_combination (-2) * hcl
  have e4 : (1-q)/(1+q) = (l-b) / (l - b + 2 * del l b n) := by
    rw [div_eq_div_iff (by positivity) hB.ne']; linarith
  rw [e2, e4, e1, div_le_iff₀ hQ]
  have : (n+1) / l * ((l-b) / (l - b + 2 * del l b n)) * sys κ u m l =
      ((n+1) * sys κ u m l / (l - b + 2 * del l b n)) * ((l-b)/l) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).mpr hsum) (by positivity)

theorem ratio_antitone (hu : 0 < u) (hu1 : u ≤ 1) (hκ : Cost κ) (hm : Partial κ m)
    (hfull : ∀ r, mass m r = 2) {n : ℕ} (hn : Fintype.card R = n+1) :
    AntitoneOn (fun l => Real.log (sys κ u m l) - Real.log (ringV u (n+1) l)) (Set.Ici 2) := by
  have hpos (l : ℝ) (hl : 2 ≤ l) : 0 < sys κ u m l := by
    have h := par hu hu1 hl
    exact cnt_pos hκ hu.le hu1 hm.nonneg (fun _ => by linarith [h.b_pos]) univ
  have hd (l : ℝ) (hl : 2 ≤ l) := ((sys_hasDerivAt (u := u) (m := m) hκ
    (show l ≠ 0 by linarith)).log (hpos l hl).ne').sub
    ((ringV_hasDerivAt (u := u) (show l ≠ 0 by linarith) n).log
      (ringV_pos hu.le (by linarith) (n+1)).ne')
  refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (fun l hl => (hd l hl).continuousAt.continuousWithinAt) (fun l hl => ?_) (fun l hl => ?_)
  · rw [interior_Ici] at hl
    exact (hd l (le_of_lt hl)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hl
    have hl' : 2 ≤ l := le_of_lt hl
    rw [show deriv (fun l => Real.log (sys κ u m l) - Real.log (ringV u (n+1) l)) l = _ from
      (hd l hl').deriv]
    exact sub_nonpos.mpr (deriv_le hu hu1 hl' hκ hm hfull hn)

theorem pow_le_cnt (hκ : Cost κ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hm : ∀ v, 0 ≤ m v) {z : ℝ}
    (hz : 0 ≤ z) (A : Finset R) : z^(#A) ≤ cnt κ u m (fun _ => z) A := by
  induction A using Finset.induction_on with
  | empty => simp [cnt_empty]
  | insert j A hj ih =>
    rw [cnt_insert hκ hj, card_insert_of_notMem hj, pow_succ, mul_comm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih hz) (sum_nonneg fun a _ =>
      mul_nonneg (hm _) (cnt_nonneg hκ hu hu1 (fun _ => hz) A _ (hit_nonneg hu hu1 (hκ.le _) hm)))

/-- **The ring bound with empty rows**, for every strength `0 < u ≤ 1`. -/
theorem ringV_le [Nonempty R] (hu : 0 < u) (hu1 : u ≤ 1) (hl : 2 ≤ l) (hκ : Cost κ)
    (hm : Partial κ m) (hfull : ∀ r, mass m r = 2) :
    ringV u (Fintype.card R) l ≤ sys κ u m l := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  rw [hn]
  have hanti := ratio_antitone hu hu1 hκ hm hfull hn
  have hlow (x : ℝ) (hx : 2 ≤ x) :
      Real.log ((x + u/x - 2)^(n+1) / ringV u (n+1) x) ≤
        Real.log (sys κ u m x) - Real.log (ringV u (n+1) x) := by
    have h := par hu hu1 hx
    have hz : 0 < x + u/x - 2 := by linarith [h.b_pos]
    have hR := ringV_pos hu.le (show 0 < x by linarith) (n+1)
    rw [Real.log_div (by positivity) hR.ne']
    refine sub_le_sub_right (Real.log_le_log (by positivity) ?_) _
    have := pow_le_cnt hκ hu.le hu1 hm.nonneg hz.le (univ : Finset R)
    rwa [card_univ, hn] at this
  have hlim : Tendsto (fun x : ℝ => Real.log ((x + u/x - 2)^(n+1) / ringV u (n+1) x)) atTop
      (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun x : ℝ => (1 + u*(x⁻¹)^2 - 2*x⁻¹)^(n+1) / (1 + (u*(x⁻¹)^2)^(n+1)))
        atTop (𝓝 1) := by
      have hf := ((((hi.pow 2).const_mul u).const_add 1).sub (hi.const_mul 2)).pow (n+1)
      have hg := (((hi.pow 2).const_mul u).pow (n+1)).const_add 1
      rw [show (1 + u*0^2 - 2*0 : ℝ)^(n+1) = 1 by simp] at hf
      rw [show 1 + (u*0^2 : ℝ)^(n+1) = 1 by simp] at hg
      have := hf.div hg one_ne_zero
      rw [div_one] at this
      exact this
    have h2 : Tendsto (fun x : ℝ => (x + u/x - 2)^(n+1) / ringV u (n+1) x) atTop (𝓝 1) := by
      refine h1.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
      have hx : 0 < x := hx
      show _ = (x + u/x - 2)^(n+1) / ringV u (n+1) x
      have e1 : (x + u/x - 2)^(n+1) = x^(n+1) * (1 + u*(x⁻¹)^2 - 2*x⁻¹)^(n+1) := by
        rw [← mul_pow]; congr 1; field_simp
      have e2 : ringV u (n+1) x = x^(n+1) * (1 + (u*(x⁻¹)^2)^(n+1)) := by
        rw [ringV, mul_add, mul_one, ← mul_pow]; congr 2; field_simp
      rw [e1, e2, mul_div_mul_left _ _ (by positivity)]
    simpa using h2.log one_ne_zero
  have h0 : 0 ≤ Real.log (sys κ u m l) - Real.log (ringV u (n+1) l) := by
    exact le_of_tendsto hlim <| (eventually_ge_atTop l).mono fun x hx =>
      (hlow x (hl.trans hx)).trans (hanti hl (hl.trans hx) hx)
  have hz : 0 < l + u/l - 2 := by linarith [(par hu hu1 hl).b_pos]
  exact (Real.log_le_log_iff (ringV_pos hu.le (by linarith) _)
    (cnt_pos hκ hu.le hu1 hm.nonneg (fun _ => hz) univ)).mp (sub_nonneg.mp h0)

end EmptyRows
