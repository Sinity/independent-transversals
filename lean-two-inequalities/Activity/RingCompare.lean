import Activity.RingUpperAvoid

/-!
# Comparison with the ring with the same number of rows, up to the threshold

With `ρ = root t` the ring with `n` rows has the total weight `ρ ^ (2n) + (ρ - 1) ^ (2n)`, and each
of its rows is used with probability `ringOcc n t`.
-/

open Finset
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The total weight of the ring with `n` rows. -/
noncomputable def ringZ (n : ℕ) (t : ℝ) : ℝ := root t ^ (2*n) + (root t - 1) ^ (2*n)

/-- The probability that a row of the ring with `n` rows is used. -/
noncomputable def ringOcc (n : ℕ) (t : ℝ) : ℝ :=
  1 - 1/√(1+4*t) * ((root t ^ (2*n) - (root t - 1) ^ (2*n)) / ringZ n t)

/-- In a full system the rows other than `i` have large spare capacity or few conflicts with
`i`. -/
theorem full_room (hG : IsSystem G m) (i : R) (h0 : (univ.erase i).Nonempty) :
    (∑ k ∈ univ.erase i, lk G m i k) / 2 ≤ room G m (univ.erase i) ∧
      ∑ k ∈ univ.erase i, lk G m i k ≤ 2 := by
  have h := isSystem_partial hG
  have hfull (k : R) : mass m k = 2 := hG.rows k
  set A := (univ : Finset R).erase i with hA
  have hA1 : (1:ℝ) ≤ #A := by exact_mod_cast h0.card_pos
  set cr := ∑ k ∈ A, lk G m i k with hcr
  have hload (j : R) : ∑ k, lk G m j k ≤ 2 := by
    rw [← sum_load, ← hfull j, mass]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (h.nonneg _) (load_part_le h _ _)
  have hcr2 : cr ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun k _ _ => lk_nonneg h.nonneg i k).trans
      (hload i)
  have hlinks : ∑ j ∈ A, ∑ k ∈ A, lk G m j k ≤ 2 * #A - cr := by
    have e : ∑ j ∈ A, ∑ k ∈ A, lk G m j k + cr = ∑ j ∈ A, ∑ k, lk G m j k := by
      rw [hcr, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_erase_add univ _ (mem_univ i), ← hA, lk_symm i j]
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
theorem full_deletion (hG : IsSystem G m) {r : ℝ} (hr : 0 < r) (h1 : r < 1)
    (hL : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) (i : R) :
    (1/r - r + 2 * del r (Fintype.card R - 1)) *
        FreeLabel.count G m (vac (r/(1-r)) m) (univ.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) univ := by
  have h := isSystem_partial hG
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hfull (k : R) : mass m k = 2 := hG.rows k
  rcases ((univ : Finset R).erase i).eq_empty_or_nonempty with h0 | h0
  · have hc : Fintype.card R - 1 = 0 := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ i), h0, card_empty]
    have hu : (univ : Finset R) = {i} := by
      rw [← insert_erase (mem_univ i), h0]; rfl
    rw [h0, hu, hc, FreeLabel.count_empty, count_single, vac_eq hr h1, hfull, del]
    linarith
  obtain ⟨hroom, hcr2⟩ := full_room hG i h0
  have hcard : #((univ : Finset R).erase i) = Fintype.card R - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hK := FreeLabel.count_pos (G := G) h.nonneg (vac_pos hs h.rows) (univ.erase i)
  have hd := del_pos hr (Fintype.card R - 1)
  rcases le_total r (1/2) with h2 | h2
  · have low := row_low hr h2 (mem_univ i) (ring_avoid hr h2 h0) h
    rw [hcard, hfull] at low
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ 2 * room G m (univ.erase i) +
      2 * (2 - ∑ k ∈ univ.erase i, lk G m i k) by linarith) hd.le]
  · have low := up_low hr h1 (mem_univ i) (up_avoid h2 h1 hL h0) h
    rw [hcard, hfull] at low
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
    have g := mul_le_mul_of_nonneg_right ((gain_del h2 (upper_bound hr h1 hL)).1
      (Fintype.card R - 1) (by rw [← hcard]; exact h0.card_pos)) (sub_nonneg.mpr hcr2)
    linarith [mul_le_mul_of_nonneg_left hroom hd.le]

theorem root_eq {t : ℝ} (ht : 0 < t) : root t = 1 + par t := ((par_spec ht).2.2.2).symm

theorem ringZ_pos {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 < ringZ n t := by
  have : 1 ≤ √(1+4*t) := by rw [Real.one_le_sqrt]; linarith
  have h1 : 0 ≤ root t - 1 := by unfold root; linarith
  have h2 : 0 < root t := by linarith
  unfold ringZ; positivity

/-- **One row, compared with the ring of the same size.** -/
theorem ringOcc_le (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hB : Below t) (i : R) :
    ringOcc (Fintype.card R) t ≤ occupancy G m t i := by
  obtain ⟨hs, h1, h3, -⟩ := par_spec ht
  set s := par t with hsdef
  have hL : rate s ≤ Real.log (1+s) := (below_iff ht).mp hB
  have hsn : (1+s) ≠ 0 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨i⟩)).symm⟩
  set r := s/(1+s) with hr'
  have hr : 0 < r := by positivity
  have hr2 : r < 1 := by rw [hr', div_lt_one (by positivity)]; linarith
  have hrs : r/(1-r) = s := by
    have : 1 - r = 1/(1+s) := by rw [hr']; field_simp; ring
    rw [this, hr']; field_simp
  have hvac : vac s m = fun _ => 1/t := by
    funext k
    simp only [vac, h1, show mass m k = 2 from hG.rows k, sub_self, mul_zero, add_zero]
  have h := full_deletion hG hr hr2 (by rw [hrs]; exact hL) i
  rw [hrs, hvac, hn, Nat.add_sub_cancel] at h
  have hC := FreeLabel.count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
  rw [occupancy_eq hG.nonneg ht, ringOcc, ← h3, hn]
  refine sub_le_sub_left ?_ _
  have hB : 1/t * (1/(1/r - r + 2 * del r n)) =
      1/(1+2*s) * ((root t ^ (2*(n+1)) - (root t - 1) ^ (2*(n+1))) / ringZ (n+1) t) := by
    have hd := del_pos hr n
    have hcl := del_closed hr n
    have e1 : 1/r - r = (1+2*s)/(s*(1+s)) := by rw [hr']; field_simp; ring
    have hp : r^(2*(n+1)) = s^(2*(n+1)) / (1+s)^(2*(n+1)) := by rw [hr', div_pow]
    have hZ := ringZ_pos (n := n+1) ht.le
    rw [ringZ, root_eq ht, ← hsdef, add_sub_cancel_left] at *
    set p := s^(2*(n+1)) with hpdef
    set q := (1+s)^(2*(n+1)) with hqdef
    have hq : 0 < q := by positivity
    have hp0 : 0 < p := by positivity
    have hpq : p < q := pow_lt_pow_left₀ (by linarith) hs.le (by omega)
    have hdel : del r n = (1+2*s)/(s*(1+s)) * (p/(q-p)) := by
      have hqp : q - p ≠ 0 := by linarith
      have e2 : 1 - r^2 = r * ((1+2*s)/(s*(1+s))) := by
        rw [← e1]; field_simp
      rw [hp, e2, show 1 - p/q = (q-p)/q by field_simp] at hcl
      have hq' := hq.ne'
      have hcl' : r * (del r n * (q-p)) = r * ((1+2*s)/(s*(1+s)) * p) := by
        have : r * del r n * ((q-p)/q) * q = r * ((1+2*s)/(s*(1+s))) * (p/q) * q := by rw [hcl]
        rw [show r * del r n * ((q-p)/q) * q = r * (del r n * (q-p)) by field_simp,
          show r * ((1+2*s)/(s*(1+s))) * (p/q) * q = r * ((1+2*s)/(s*(1+s)) * p) by
            field_simp] at this
        exact this
      rw [mul_div_assoc', eq_div_iff hqp]
      exact mul_left_cancel₀ hr.ne' hcl'
    have hqp : q - p ≠ 0 := by linarith
    have hqp' : q + p ≠ 0 := by positivity
    have e3 : 1/r - r + 2 * del r n = (1+2*s)/(s*(1+s)) * ((q+p)/(q-p)) := by
      rw [e1, hdel]; field_simp; ring
    rw [e3, ← h1]
    field_simp
  rw [← hB, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hBp : 0 < 1/r - r + 2 * del r n := by
    have := del_pos hr n
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  rw [div_le_div_iff₀ hC hBp]
  linarith

theorem ring_log_deriv {n : ℕ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (ringZ (n+1) t)) ((n+1 : ℕ) * ringOcc (n+1) t / t) t := by
  have hZ := ringZ_pos (n := n+1) ht.le
  have hr := hasDerivAt_root ht.le
  have h0 : HasDerivAt (ringZ (n+1))
      ((2*(n+1) : ℕ) * root t ^ (2*(n+1) - 1) * (1/√(1+4*t)) +
        (2*(n+1) : ℕ) * (root t - 1) ^ (2*(n+1) - 1) * (1/√(1+4*t))) t :=
    (hr.pow (2*(n+1))).add ((hr.sub_const 1).pow (2*(n+1)))
  refine (h0.log hZ.ne').congr_deriv ?_
  obtain ⟨hs, h1, h3, -⟩ := par_spec ht
  rw [ringOcc, ← h3]
  unfold ringZ at hZ ⊢
  rw [root_eq ht, add_sub_cancel_left] at *
  set s := par t
  rw [show 2*(n+1) - 1 = 2*n+1 by omega]
  rw [show 2*(n+1) = 2*n+1+1 by ring, pow_succ s, pow_succ (1+s)] at *
  set p := s^(2*n+1)
  set q := (1+s)^(2*n+1)
  rw [← h1]
  have : (1+2*s) ≠ 0 := by positivity
  have := hZ.ne'
  push_cast
  field_simp
  ring

/-- **Monotone comparison with the ring.** -/
theorem ringRatio_mono [Nonempty R] (hG : IsSystem G m) {T : ℝ} (hB : Below T) :
    MonotoneOn (fun t => Real.log (Z G m t) - Real.log (ringZ (Fintype.card R) t))
      (Set.Icc 0 T) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have hcZ : Continuous (Z G m) := by
    rw [show Z G m = _ from funext Z_sum]
    fun_prop
  have hcr : Continuous (ringZ (Fintype.card R)) := by unfold ringZ root; fun_prop
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
  · intro t ht
    exact ((hcZ.continuousAt.log (Z_pos hG.nonneg ht.1).ne').sub
      (hcr.continuousAt.log (ringZ_pos ht.1).ne')).continuousWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [hn]
    exact (((hasDerivAt_Z hG.nonneg ht.1).log (Z_pos hG.nonneg ht.1.le).ne').sub
      (ring_log_deriv ht.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have h0 := ht.1
    have hZ := Z_pos (G := G) hG.nonneg h0.le
    have hd : HasDerivAt
        (fun t => Real.log (Z G m t) - Real.log (ringZ (n+1) t)) _ t :=
      ((hasDerivAt_Z hG.nonneg h0).log hZ.ne').sub (ring_log_deriv h0)
    rw [← hn] at hd
    rw [hd.deriv]
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => ringOcc_le hG h0 (hB.mono h0 ht.2.le) i
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    have e2 : Z G m t * (∑ i, occupancy G m t i) / t / Z G m t = (∑ i, occupancy G m t i) / t := by
      field_simp
    rw [e2, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hsum) h0.le

theorem Z_zero : Z G m 0 = 1 := by
  rw [Z_sum, sum_eq_single_of_mem fun _ => none]
  · simp [size, weight]
  · simp [IsChoice]
  · intro x _ hx
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
    have : size x ≠ 0 := card_ne_zero.mpr ⟨r, by simpa using hr⟩
    rw [zero_pow this, zero_mul]

/-- **The total weight, compared with the ring of the same size.** -/
theorem ringZ_le [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 ≤ t) (hB : Below t) :
    ringZ (Fintype.card R) t ≤ Z G m t := by
  have h := ringRatio_mono hG hB ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h0 : ringZ (Fintype.card R) 0 = 1 := by
    have : 2 * Fintype.card R ≠ 0 := by have := Fintype.card_pos (α := R); omega
    unfold ringZ root
    norm_num [this]
  simp only [Z_zero, h0, Real.log_one, sub_self, sub_nonneg] at h
  exact (Real.log_le_log_iff (ringZ_pos ht) (Z_pos hG.nonneg ht)).mp h

theorem ringZ_two (n : ℕ) : ringZ n 2 = 4^n + 1 := by
  have hr : root 2 = 2 := by
    unfold root
    rw [show (1:ℝ)+4*2 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [ringZ, hr, pow_mul]
  norm_num

/-- Graphs, at activity `2`: the total weight is at least that of the ring, `4 ^ n + 1`. -/
theorem graph_ring [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (4:ℝ)^Fintype.card R + 1 ≤ ∑ x with IsChoice G univ x, (2/d : ℝ)^size x := by
  have h := ringZ_le (CheckFree.isSystem_of_graph hd G rows degree) zero_le_two below_two
  rw [ringZ_two, Z_sum] at h
  refine h.trans_eq (sum_congr rfl fun x _ => ?_)
  have := weight_scale (m := fun _ : Σ r, L r => (1:ℝ)) (1/d : ℝ) x
  simp only [mul_one] at this
  rw [this, ← mul_assoc, ← mul_pow, mul_one_div]
  rw [weight, prod_eq_one fun r _ => by cases x r <;> rfl, mul_one]

end Neutral
