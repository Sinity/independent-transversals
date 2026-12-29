import Weight.PairSum
import Weight.Transfer

/-! # A rational interval test for the joint estimate

Based on Weight.Cells. Keep CellBase and the original upper recurrence
for del. Freeze the step after eight rows and include the full tail
in that step. -/

open Finset Neutral Set
open scoped Classical
namespace Weight.Pair

/-- The constants for the step from `n` to `n + 1` rows, with `d ≥ del r n` and `d' ≥ del r (n+1)`. -/
structure CellStep (lo hi M γ d d' κ U T K g q f : ℝ) : Prop where
  f_nonneg : 0 ≤ f
  κ_nonneg : 0 ≤ κ
  d_nonneg : 0 ≤ d
  U_pos : 0 < U
  U_le : U ≤ M
  U_inv : U*(1 - lo^2 + d*lo) ≤ lo
  T_nonneg : 0 ≤ T
  T_ge : (1-hi+d')*hi^4 - (1-hi)^4 ≤ T
  K_nonneg : 0 ≤ K
  K_ge : ((1-hi+d')*hi^2 - (1-hi)^2 + κ*((1+hi^2)*d) + f*(((1-hi+d')*hi^3 + (1-lo)^3)*(M/3) + T*(M^2/12)))*(1-M/6) +
    f*((1-hi+d')*hi^5 + (1-lo)^5)*(M^3/60) ≤ K*(1-M/6)
  g_nonneg : 0 ≤ g
  q_nonneg : 0 ≤ q
  q_ge : K*M*U/2 + hi*γ*((M-U)*g) ≤ q*(1+lo*U)
  q_full : K*M^2/2 ≤ q*(1+lo*M)

variable {lo hi b M h γ r : ℝ}

theorem CellStep.step {d d' κ U T K g q f : ℝ} {n : ℕ} (hl : 1/2 ≤ lo) (hu : hi ≤ 63/100) (hM2 : M ≤ 2)
    (hγ : 0 ≤ γ) (C : CellStep lo hi M γ d d' κ U T K g q f) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hκ : n = 1 ∧ κ = 0 ∨ 2 ≤ n ∧ (κ = 2 ∨ (n ≤ 3 ∧ κ = 1)))
    (hf : (↑(n+1:ℕ):ℝ)-2 ≤ f * ↑(n+1:ℕ))
    (hd : del r n ≤ d) (hd' : del r (n+1) ≤ d') : Step r M h γ n g q := by
  have hU := C.U_pos
  have hM : 0 < M := hU.trans_le C.U_le
  have hr : 0 < r := by linarith
  have h0 := del_pos hr n
  have h0' := del_pos hr (n+1)
  have ha : 0 < 1-r := by linarith
  have hah : 0 < 1-hi := by linarith
  have hκ0 := C.κ_nonneg
  have hd0 := C.d_nonneg
  have hT := C.T_nonneg
  have hy : 0 < hi := hr.trans_le hhi
  have hd'0 := h0'.trans_le hd'
  -- x²(1−x) is increasing through 2/3.
  have base : (1-r)*r^2 ≤ (1-hi)*hi^2 := by
    have slope : 0 ≤ hi+r-(hi^2+hi*r+r^2) := by
      have a : 0 ≤ (2-3*hi)*(hi+r) := mul_nonneg (by linarith) (by linarith)
      linarith only [a, mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ hi+2*r by positivity)]
    linarith only [mul_nonneg slope (sub_nonneg.mpr hhi)]
  have p2 : ((1-r) + del r (n+1))*r^2 ≤ (1-hi+d')*hi^2 := by
    have := mul_le_mul hd' (pow_le_pow_left₀ hr.le hhi 2) (sq_nonneg r) hd'0.le
    linarith
  have pc (k : ℕ) : ((1-r) + del r (n+1))*r^(2+k) ≤ (1-hi+d')*hi^(2+k) := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul p2 (pow_le_pow_left₀ hr.le hhi k) (by positivity) (by positivity)
  have pw (k : ℕ) : r^k ≤ hi^k := pow_le_pow_left₀ hr.le hhi k
  have pa (k : ℕ) : (1-r)^k ≤ (1-lo)^k := pow_le_pow_left₀ ha.le (by linarith) k
  have pb (k : ℕ) : (1-hi)^k ≤ (1-r)^k := pow_le_pow_left₀ hah.le (by linarith) k
  have hq : 0 < 1 - M/6 := by linarith
  refine ⟨κ, U, T, K, f, C.f_nonneg, hf, hκ, hU, C.U_le, ?_, hT, ?_, C.K_nonneg, ?_, ?_, ?_⟩
  · have e : 1/r ≤ 1/lo := one_div_le_one_div_of_le (by linarith) hlo
    have : U*(1/lo - lo + d) ≤ 1 := by
      have hl0 : 0 < lo := by linarith
      have : U*(1/lo - lo + d) = U*(1 - lo^2 + d*lo)/lo := by field_simp
      rw [this, div_le_one hl0]
      exact C.U_inv
    exact (mul_le_mul_of_nonneg_left (by linarith) hU.le).trans this
  · have p4 := pc 2
    norm_num at p4
    linarith [pb 4, C.T_ge]
  · have e : r*(κ * ((1+r^2)/r * del r n)) = κ*((1+r^2)*del r n) := by field_simp
    have k2 : κ*((1+r^2)*del r n) ≤ κ*((1+hi^2)*d) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hd h0.le (by positivity)) hκ0
      linarith [pw 2]
    have k3 := mul_le_mul_of_nonneg_right (add_le_add (pc 1) (pa 3)) (show 0 ≤ M/3 by positivity)
    have k5 := mul_le_mul_of_nonneg_right (add_le_add (pc 3) (pa 5))
      (show 0 ≤ M^3/60/(1-M/6) by positivity)
    norm_num at k3 k5
    have kk : (1-hi+d')*hi^2 - (1-hi)^2 + κ*((1+hi^2)*d) + f*(((1-hi+d')*hi^3 + (1-lo)^3)*(M/3) +
        T*(M^2/12) + ((1-hi+d')*hi^5 + (1-lo)^5)*(M^3/60/(1-M/6))) ≤ K := by
      refine le_of_mul_le_mul_right (a := 1-M/6) (le_trans (le_of_eq ?_) C.K_ge) hq
      have := div_mul_cancel₀ (M^3/60) hq.ne'
      linear_combination f * ((1-hi+d')*hi^5 + (1-lo)^5) * this
    unfold fee
    rw [e]
    linarith [p2, pb 2, mul_le_mul_of_nonneg_left k3 C.f_nonneg,
      mul_le_mul_of_nonneg_left k5 C.f_nonneg]
  · refine le_trans ?_ (C.q_ge.trans (mul_le_mul_of_nonneg_left ?_ C.q_nonneg))
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hγ)
        (mul_nonneg (sub_nonneg.mpr C.U_le) C.g_nonneg)
      linarith
    · linarith [mul_le_mul_of_nonneg_right hlo hU.le]

  · exact C.q_full.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_right hlo hM.le]) C.q_nonneg)

/-- The three and four row shares cost one, larger ones two. -/
noncomputable def shareK (n : ℕ) : ℝ := if n ≤ 3 then 1 else 2

noncomputable def frac (n : ℕ) : ℝ :=
  if n < 8 then ((n:ℝ)-1)/(n+1) else 1

/-- All conditions on an interval. The numbers of rows from eight on share one step. -/
structure Cell (lo hi v : ℝ) (b M h γ : ℝ) (d U T K q V : ℕ → ℝ) : Prop where
  lt : lo ≤ hi
  d0 : hi ≤ d 0
  dn : ∀ n < 9, 0 ≤ d (n+1) ∧ hi^2*d n ≤ d (n+1)*(1+hi*d n)
  base : CellBase lo hi b M h γ (d 2)
  one : 13/100 ≤ (1-hi)*(lo - d 1)
  st : CellStep lo hi M γ (d 1) (d 2) 0 (U 1) (T 1) (K 1) 0 (q 1) 0
  sn : ∀ n < 7, CellStep lo hi M γ (d (n+2)) (d (n+3)) (shareK (n+2)) (U (n+2)) (T (n+2)) (K (n+2))
    (1-lo-b+d (n+2)) (q (n+2)) (frac (n+2))
  V2 : q 1 ≤ V 2
  Vn : ∀ n < 6, 2*γ*V (n+2) + q (n+2) ≤ V (n+3) ∨
    γ*(V (n+2) + (1-lo-b+d (n+2))) + q (n+2) ≤ V (n+3)
  Vv : ∀ n < 7, V (n+2) ≤ v
  last : 2*γ*v + q 8 ≤ v ∨ γ*(v + (1-lo-b+d 8)) + q 8 ≤ v
  v_nonneg : 0 ≤ v

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

/-- **The loss on an interval.** -/
theorem Cell.loss {v t : ℝ} {d U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d U T K q V)
    (hlo : lo ≤ r) (hhi : r ≤ hi) (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R)
    (hrt : t = r/(1-r)^2) :
    -(1/t * (M/(1/r - r)) * (v * defect G μ)) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hl := C.base.lo_ge
  have hu := C.base.hi_le
  have hM2 := C.base.M_le
  have hγ := C.base.γ_nonneg
  have hr : 0 < r := by linarith
  have dl : ∀ n ≤ 9, del r n ≤ d n := by
    intro n hn
    induction n with
    | zero => exact hhi.trans C.d0
    | succ n ih =>
      obtain ⟨a1, a2⟩ := C.dn n (by omega)
      exact del_le hr hhi a1 (ih (by omega)) a2
  have dl8 {n : ℕ} (hn : 8 ≤ n) : del r n ≤ d 8 :=
    (del_anti hr (by linarith) hn).trans (dl 8 (by norm_num))
  have dl9 {n : ℕ} (hn : 8 ≤ n) : del r (n+1) ≤ d 9 :=
    (del_anti hr (by linarith) (by omega : 9 ≤ n+1)).trans (dl 9 (by norm_num))
  have B := C.base.base hlo hhi (dl 2 (by norm_num))
  -- the constants for all numbers of rows
  have hq (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) : 0 ≤ q n := by
    rcases (show n = 1 ∨ ∃ k < 7, n = k+2 from by
      rcases Nat.lt_or_ge n 2 with h | h
      · left; omega
      · right; exact ⟨n-2, by omega, by omega⟩) with rfl | ⟨k, hk, rfl⟩
    · exact C.st.q_nonneg
    · exact (C.sn k hk).q_nonneg
  have hbl : 0 ≤ 1-lo-b := by linarith [C.base.b_le, C.lt]
  refine occ_loss (q := fun n => if n = 0 then 0 else q (min n 8)) (H := fun n => 1-lo-b+d (min n 8))
    (V := fun n => if n ≤ 8 then V n else v) B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ C.v_nonneg ?_ (by linarith) hG hR hrt
  · intro n
    have h1 := dl (min n 8) (by omega)
    have h2 := del_pos hr (min n 8)
    show 0 ≤ 1-lo-b+d (min n 8)
    linarith
  · intro n hn
    show (1-r) - b + del r n ≤ 1-lo-b+d (min n 8)
    rcases Nat.lt_or_ge n 9 with h9 | h9
    · rw [min_eq_left (by omega)]; linarith [dl n (by omega)]
    · rw [min_eq_right (by omega)]; linarith [dl8 (show 8 ≤ n by omega)]
  · intro n
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ite_false]
      exact hq _ (by omega) (by omega)
  · have := C.st.step (n := 1) (h := h) hl hu hM2 hγ hlo hhi (Or.inl ⟨rfl, rfl⟩) (by norm_num) (dl 1 (by norm_num))
      (dl 2 (by norm_num))
    simpa using this
  · intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, ite_false]
    rcases Nat.lt_or_ge n 9 with h9 | h9
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 7, n = k+2 := ⟨n-2, by omega, by omega⟩
      rw [min_eq_left (by omega)]
      refine (C.sn k hk).step (n := k+2) (h := h) hl hu hM2 hγ hlo hhi
        (Or.inr ⟨by omega, ?_⟩) ?_ (dl _ (by omega)) (dl _ (by omega))
      · interval_cases k <;> norm_num [shareK]
      · interval_cases k <;> norm_num [frac]
    · rw [min_eq_right (by omega)]
      refine (C.sn 6 (by norm_num)).step (n := n) (h := h) hl hu hM2 hγ hlo hhi
        (Or.inr ⟨by omega, Or.inl (by norm_num [shareK])⟩) ?_ (dl8 (by omega)) (dl9 (by omega))
      norm_num [frac] <;> linarith
  · simpa using C.V2
  · intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, ite_false]
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 6, n = k+2 := ⟨n-2, by omega, by omega⟩
      rw [min_eq_left (by omega)]
      simp only [show k+2 ≤ 8 by omega, show k+2+1 ≤ 8 by omega, ite_true]
      exact C.Vn k hk
    · rw [min_eq_right h8]
      simp only [show ¬ n+1 ≤ 8 by omega, ite_false]
      have hle : (if n ≤ 8 then V n else v) ≤ v := by
        split_ifs with h
        · obtain rfl : n = 8 := by omega
          exact C.Vv 6 (by norm_num)
        · exact le_rfl
      generalize (if n ≤ 8 then V n else v) = V0 at hle
      have h1 := mul_le_mul_of_nonneg_left hle hγ
      rcases C.last with h2 | h2
      · left; linarith
      · right; linarith
  · intro n hn
    split_ifs with h
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 7, n = k+2 := ⟨n-2, by omega, by omega⟩
      exact C.Vv k hk
    · exact le_rfl
  · have a1 := dl 1 (by norm_num)
    have a2 := C.one
    have a3 : 0 < 1-hi := by linarith
    have a4 : 0 ≤ lo - d 1 := by
      by_contra h'
      push Not at h'
      nlinarith [mul_neg_of_pos_of_neg a3 h']
    exact a2.trans (mul_le_mul (by linarith) (by linarith) a4 (by linarith))

/-- The loss on one interval. -/
theorem ratio_loss [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R)
    {lo hi v b M h γ c : ℝ} {d U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d U T K q V)
    (hc : M*v ≤ c*lo) :
    MonotoneOn (fun r => ratio G μ r + c * defect G μ * r) (Set.Icc lo hi) := by
  have hS := defect_nonneg (isSystem_partial hG)
  have hl := C.base.lo_ge
  have hu := C.base.hi_le
  have hMv : 0 ≤ M*v := mul_nonneg C.base.M_pos.le C.v_nonneg
  have hd {r : ℝ} (hr : r ∈ interior (Set.Icc lo hi)) :
      HasDerivAt (fun r => ratio G μ r + c * defect G μ * r)
        ((1+r)/(r*(1-r)) * ∑ i, (occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r)) +
          c * defect G μ * 1) r := by
    rw [interior_Icc] at hr
    exact (hasDerivAt_ratio hG (by linarith [hr.1]) (by linarith [hr.2])).add
      ((hasDerivAt_id r).const_mul (c * defect G μ))
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ (fun r hr =>
    (hd hr).differentiableAt.differentiableWithinAt) fun r hr => ?_
  · have hc : ContinuousOn (fun r : ℝ => c * defect G μ * r) (Set.Icc lo hi) := by
      generalize defect G μ = S; fun_prop
    refine ((continuousOn_ratio hG).mono fun r (hr : r ∈ Set.Icc lo hi) => ?_).add hc
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [(hd hr).deriv]
    rw [interior_Icc] at hr
    have h0 : 0 < r := by linarith [hr.1]
    have h1 : 0 < 1-r := by linarith [hr.2]
    have a := C.loss hr.1.le hr.2.le hG hR (t := act r) rfl
    have k := mul_le_mul_of_nonneg_left a (show 0 ≤ (1+r)/(r*(1-r)) by positivity)
    have e : (1+r)/(r*(1-r)) * -(1/act r * (M/(1/r-r)) * (v * defect G μ)) =
        -(M*v/r * defect G μ) := by
      have : 1-r^2 ≠ 0 := by nlinarith
      unfold act; field_simp; ring
    have g : M*v/r ≤ c := by
      rw [div_le_iff₀ h0]
      have : 0 ≤ c := by
        by_contra h'
        push Not at h'
        nlinarith
      exact hc.trans (mul_le_mul_of_nonneg_left hr.1.le this)
    have := mul_le_mul_of_nonneg_right g hS
    rw [e] at k
    linarith

end Weight.Pair

namespace Weight.Pair
open scoped Classical
variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

theorem of_cell [Nonempty R] (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {lo hi v b M h γ c : ℝ} {d U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d U T K q V)
    (hc : M*v ≤ c*lo) (hc0 : 0 ≤ c) :
    LossOn G μ lo hi (c * defect G μ * (hi-lo)) :=
  LossOn.of_mono C.lt (mul_nonneg hc0 (defect_nonneg (isSystem_partial hG)))
    (ratio_loss hG hn C hc)

end Weight.Pair
