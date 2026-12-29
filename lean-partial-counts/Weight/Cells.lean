import Weight.Loss

/-!
# The loss on sixteen intervals
-/

section CellPart

/-!
## Bounds on a small interval of `r`

All scalar conditions of the loss are proved on an interval from finitely many inequalities between rational
numbers.
-/

open Finset
namespace Weight
open Neutral

/-- An upper bound for the exponential function by its Taylor polynomial, for the argument `2 x`. -/
theorem exp_two_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (2*x) ≤ (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 +
      x^8*9/(40320*8))^2 := by
  have h := Real.exp_bound' hx hx1 (n := 8) (by norm_num)
  rw [two_mul, Real.exp_add, ← sq]
  refine pow_le_pow_left₀ (Real.exp_pos x).le (h.trans (le_of_eq ?_)) 2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num
  try ring

/-- The constants for the interval. `d n` bounds `del r n`. -/
structure CellBase (lo hi b M h γ d2 : ℝ) : Prop where
  lo_ge : 1/2 ≤ lo
  hi_le : hi ≤ 63/100
  b_pos : 0 < b
  b_le : b ≤ 1-hi
  b_two : 13/100 ≤ b*(1-b)
  b_small : b ≤ 3819/10000
  M_pos : 0 < M
  M_le : M ≤ 2
  rate : hi ≤ M*((1-hi)^2 + 2*b*hi)
  exp : b * (1 + M/2 + (M/2)^2/2 + (M/2)^3/6 + (M/2)^4/24 + (M/2)^5/120 + (M/2)^6/720 +
    (M/2)^7/5040 + (M/2)^8*9/(40320*8))^2 ≤ 1
  h_nonneg : 0 ≤ h
  h_ge : 1-lo-b+d2 ≤ h
  gap : 13/100 * (1 + hi*M/2 + (hi*M/2)^2/2 + (hi*M/2)^3/6 + (hi*M/2)^4/24 + (hi*M/2)^5/120 + (hi*M/2)^6/720 +
    (hi*M/2)^7/5040 + (hi*M/2)^8*9/(40320*8))^2 + h*(hi*M) ≤ lo-d2
  γ_ge : hi*M ≤ γ*(1+hi*M)
  γ_nonneg : 0 ≤ γ
  γ_le : γ ≤ 1
  d2_le : 2*d2 ≤ 13/100

/-- The constants for the step from `n` to `n + 1` rows, with `d ≥ del r n` and `d' ≥ del r (n+1)`. -/
structure CellStep (lo hi M γ d d' κ U T K g q : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  d_nonneg : 0 ≤ d
  U_pos : 0 < U
  U_le : U ≤ M
  U_inv : U*(1 - lo^2 + d*lo) ≤ lo
  T_nonneg : 0 ≤ T
  T_ge : (1-lo+d')*hi^4 - (1-hi)^4 ≤ T
  K_nonneg : 0 ≤ K
  K_ge : ((1-lo+d')*hi^2 - (1-hi)^2 + κ*((1+hi^2)*d) + ((1-lo+d')*hi^3 + (1-lo)^3)*(M/3) + T*(M^2/12))*(1-M/6) +
    ((1-lo+d')*hi^5 + (1-lo)^5)*(M^3/60) ≤ K*(1-M/6)
  g_nonneg : 0 ≤ g
  q_nonneg : 0 ≤ q
  q_ge : K*(M^2/2) + hi*γ*((M-U)*g) ≤ q*(1+lo*U)

variable {lo hi b M h γ d2 r : ℝ}

theorem CellBase.base (C : CellBase lo hi b M h γ d2) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hd : del r 2 ≤ d2) : Base r b M h γ := by
  have hl := C.lo_ge
  have hu := C.hi_le
  have hb := C.b_pos
  have hM := C.M_pos
  have hr : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  have hbexp : b * Real.exp M ≤ 1 := by
    have := exp_two_le (x := M/2) (by linarith) (by linarith [C.M_le])
    rw [mul_div_cancel₀ _ (two_ne_zero)] at this
    exact (mul_le_mul_of_nonneg_left this hb.le).trans C.exp
  have hb1 : b < 1 := by linarith [C.b_le]
  have e13 {x : ℝ} (hx : x ≤ M) : 13/100 * Real.exp x * b ≤ 13/100 := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hb.le
    linarith
  exact
  { pos := hr
    lt := h1
    sq := by nlinarith
    crude :=
    { z_pos := by have : 0 < 1-r := by linarith
                  positivity
      pos := hb
      sq := by nlinarith [C.b_small]
      lt := hb1
      M_pos := hM
      rate := by
        have : 1 ≤ M*((1-hi)^2/hi + 2*b) := by
          have hh : 0 < hi := by linarith
          have e : M*((1-hi)^2/hi + 2*b) = M*((1-hi)^2 + 2*b*hi)/hi := by field_simp
          rw [e, one_le_div hh]
          exact C.rate
        refine this.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hM.le)
        have a1 : 0 ≤ 1-hi := by linarith
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ a1 (by linarith) 2) hr hhi
      exp := hbexp
      gain := by
        have := e13 (x := (1-b)*M) (by nlinarith)
        have h2 := C.b_two
        refine le_of_mul_le_mul_right (a := b) ?_ hb
        linarith }
    M6 := by linarith [C.M_le]
    le := by linarith [C.b_le]
    h_nonneg := C.h_nonneg
    h_ge := by linarith [C.h_ge]
    gap := by
      have a0 : 0 ≤ hi*M := mul_nonneg (by linarith) hM.le
      have a1 := exp_two_le (x := hi*M/2) (by linarith) (by
        have := mul_le_mul hu C.M_le hM.le (by norm_num)
        linarith)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at a1
      have a2 := C.gap
      have a3 := mul_le_mul_of_nonneg_right hhi hM.le
      have a4 := mul_le_mul_of_nonneg_left a3 C.h_nonneg
      have a5 := Real.exp_le_exp.mpr a3
      linarith
    γ_ge := by
      have := C.γ_ge
      have := mul_nonneg (mul_nonneg (sub_nonneg.mpr C.γ_le) hM.le) (sub_nonneg.mpr hhi)
      linarith
    γ_nonneg := C.γ_nonneg
    γ_le := C.γ_le
    half := by linarith [C.d2_le] }

theorem CellStep.step {d d' κ U T K g q : ℝ} {n : ℕ} (hl : 1/2 ≤ lo) (hu : hi ≤ 63/100) (hM2 : M ≤ 2)
    (hγ : 0 ≤ γ) (C : CellStep lo hi M γ d d' κ U T K g q) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hκ : n = 1 ∧ κ = 0 ∨ 2 ≤ n ∧ (κ = 2 ∨ (n ≤ 3 ∧ κ = 1)))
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
  have p1 : (1-r) + del r (n+1) ≤ 1-lo+d' := by linarith
  have p1' : 0 ≤ (1-r) + del r (n+1) := by linarith
  have pw (k : ℕ) : r^k ≤ hi^k := pow_le_pow_left₀ hr.le hhi k
  have pa (k : ℕ) : (1-r)^k ≤ (1-lo)^k := pow_le_pow_left₀ ha.le (by linarith) k
  have pb (k : ℕ) : (1-hi)^k ≤ (1-r)^k := pow_le_pow_left₀ hah.le (by linarith) k
  have pc (k : ℕ) : ((1-r) + del r (n+1))*r^k ≤ (1-lo+d')*hi^k :=
    mul_le_mul p1 (pw k) (by positivity) (by linarith)
  have hq : 0 < 1 - M/6 := by linarith
  refine ⟨κ, U, T, K, hκ, hU, C.U_le, ?_, hT, ?_, C.K_nonneg, ?_, ?_⟩
  · have e : 1/r ≤ 1/lo := one_div_le_one_div_of_le (by linarith) hlo
    have : U*(1/lo - lo + d) ≤ 1 := by
      have hl0 : 0 < lo := by linarith
      have : U*(1/lo - lo + d) = U*(1 - lo^2 + d*lo)/lo := by field_simp
      rw [this, div_le_one hl0]
      exact C.U_inv
    exact (mul_le_mul_of_nonneg_left (by linarith) hU.le).trans this
  · linarith [pc 4, pb 4, C.T_ge]
  · have e : r*(κ * ((1+r^2)/r * del r n)) = κ*((1+r^2)*del r n) := by field_simp
    have k2 : κ*((1+r^2)*del r n) ≤ κ*((1+hi^2)*d) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hd h0.le (by positivity)) hκ0
      linarith [pw 2]
    have k3 := mul_le_mul_of_nonneg_right (add_le_add (pc 3) (pa 3)) (show 0 ≤ M/3 by positivity)
    have k5 := mul_le_mul_of_nonneg_right (add_le_add (pc 5) (pa 5))
      (show 0 ≤ M^3/60/(1-M/6) by positivity)
    have kk : (1-lo+d')*hi^2 - (1-hi)^2 + κ*((1+hi^2)*d) + ((1-lo+d')*hi^3 + (1-lo)^3)*(M/3) +
        T*(M^2/12) + ((1-lo+d')*hi^5 + (1-lo)^5)*(M^3/60/(1-M/6)) ≤ K := by
      refine le_of_mul_le_mul_right (a := 1-M/6) (le_trans (le_of_eq ?_) C.K_ge) hq
      have := div_mul_cancel₀ (M^3/60) hq.ne'
      linear_combination ((1-lo+d')*hi^5 + (1-lo)^5) * this
    unfold quad
    rw [e]
    linarith [pc 2, pb 2]
  · refine le_trans ?_ (C.q_ge.trans (mul_le_mul_of_nonneg_left ?_ C.q_nonneg))
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hγ)
        (mul_nonneg (sub_nonneg.mpr C.U_le) C.g_nonneg)
      linarith
    · linarith [mul_le_mul_of_nonneg_right hlo hU.le]

/-- Upper bounds for `del`, from the recursion. -/
theorem del_le {d d' : ℝ} {n : ℕ} (hr : 0 < r) (hhi : r ≤ hi) (hd' : 0 ≤ d') (hd : del r n ≤ d)
    (h : hi^2*d ≤ d'*(1+hi*d)) : del r (n+1) ≤ d' := by
  have h0 := del_pos hr n
  have hh : 0 < hi := hr.trans_le hhi
  have hd0 : 0 < d := h0.trans_le hd
  rw [del, div_le_iff₀ (by positivity)]
  have a : r^2 * del r n * (1+hi*d) ≤ hi^2*d*(1+r*del r n) := by
    have a1 : r^2 ≤ hi^2 := pow_le_pow_left₀ hr.le hhi 2
    have a2 : r^2*del r n ≤ hi^2*d := mul_le_mul a1 hd h0.le (by positivity)
    have a3 : r * (r * del r n * (hi * d)) ≤ hi * (r * del r n * (hi * d)) :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+r*del r n by positivity)
  refine le_of_mul_le_mul_right (a := 1+hi*d) ?_ (by positivity)
  linarith

/-- All conditions on an interval. The numbers of rows from six on share one step. -/
structure Cell (lo hi v : ℝ) (b M h γ : ℝ) (d κ U T K q V : ℕ → ℝ) : Prop where
  lt : lo ≤ hi
  d0 : hi ≤ d 0
  dn : ∀ n < 7, 0 ≤ d (n+1) ∧ hi^2*d n ≤ d (n+1)*(1+hi*d n)
  base : CellBase lo hi b M h γ (d 2)
  one : 13/100 ≤ (1-hi)*(lo - d 1)
  s1 : κ 1 = 0
  s2 : κ 2 = 1
  s3 : κ 3 = 1
  s4 : κ 4 = 2
  s5 : κ 5 = 2
  s6 : κ 6 = 2
  st : CellStep lo hi M γ (d 1) (d 2) (κ 1) (U 1) (T 1) (K 1) 0 (q 1)
  sn : ∀ n < 5, CellStep lo hi M γ (d (n+2)) (d (n+3)) (κ (n+2)) (U (n+2)) (T (n+2)) (K (n+2))
    (1-lo-b+d (n+2)) (q (n+2))
  V2 : q 1 ≤ V 2
  Vn : ∀ n < 4, 2*γ*V (n+2) + q (n+2) ≤ V (n+3) ∨
    γ*(V (n+2) + (1-lo-b+d (n+2))) + q (n+2) ≤ V (n+3)
  Vv : ∀ n < 5, V (n+2) ≤ v
  last : 2*γ*v + q 6 ≤ v ∨ γ*(v + (1-lo-b+d 6)) + q 6 ≤ v
  v_nonneg : 0 ≤ v

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

open scoped Classical in
/-- **The loss on an interval.** -/
theorem Cell.loss {v t : ℝ} {d κ U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d κ U T K q V)
    (hlo : lo ≤ r) (hhi : r ≤ hi) (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R)
    (hrt : t = r/(1-r)^2) :
    -(1/t * (M/(1/r - r)) * (v * defect G μ)) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hl := C.base.lo_ge
  have hu := C.base.hi_le
  have hM2 := C.base.M_le
  have hγ := C.base.γ_nonneg
  have hr : 0 < r := by linarith
  have dl : ∀ n ≤ 7, del r n ≤ d n := by
    intro n hn
    induction n with
    | zero => exact hhi.trans C.d0
    | succ n ih =>
      obtain ⟨a1, a2⟩ := C.dn n (by omega)
      exact del_le hr hhi a1 (ih (by omega)) a2
  have dl6 {n : ℕ} (hn : 6 ≤ n) : del r n ≤ d 6 :=
    (del_anti hr (by linarith) hn).trans (dl 6 (by norm_num))
  have dl7 {n : ℕ} (hn : 6 ≤ n) : del r (n+1) ≤ d 7 :=
    (del_anti hr (by linarith) (by omega : 7 ≤ n+1)).trans (dl 7 (by norm_num))
  have B := C.base.base hlo hhi (dl 2 (by norm_num))
  -- the constants for all numbers of rows
  have hq (n : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) : 0 ≤ q n := by
    rcases (show n = 1 ∨ ∃ k < 5, n = k+2 from by
      rcases Nat.lt_or_ge n 2 with h | h
      · left; omega
      · right; exact ⟨n-2, by omega, by omega⟩) with rfl | ⟨k, hk, rfl⟩
    · exact C.st.q_nonneg
    · exact (C.sn k hk).q_nonneg
  have hbl : 0 ≤ 1-lo-b := by linarith [C.base.b_le, C.lt]
  refine occ_loss (q := fun n => if n = 0 then 0 else q (min n 6)) (H := fun n => 1-lo-b+d (min n 6))
    (V := fun n => if n ≤ 6 then V n else v) B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ C.v_nonneg ?_ (by linarith) hG hR hrt
  · intro n
    have h1 := dl (min n 6) (by omega)
    have h2 := del_pos hr (min n 6)
    show 0 ≤ 1-lo-b+d (min n 6)
    linarith
  · intro n hn
    show (1-r) - b + del r n ≤ 1-lo-b+d (min n 6)
    rcases Nat.lt_or_ge n 7 with h7 | h7
    · rw [min_eq_left (by omega)]; linarith [dl n (by omega)]
    · rw [min_eq_right (by omega)]; linarith [dl6 (show 6 ≤ n by omega)]
  · intro n
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ite_false]
      exact hq _ (by omega) (by omega)
  · have := C.st.step (n := 1) (h := h) hl hu hM2 hγ hlo hhi (Or.inl ⟨rfl, C.s1⟩) (dl 1 (by norm_num))
      (dl 2 (by norm_num))
    simpa using this
  · intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, ite_false]
    rcases Nat.lt_or_ge n 7 with h7 | h7
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 5, n = k+2 := ⟨n-2, by omega, by omega⟩
      rw [min_eq_left (by omega)]
      refine (C.sn k hk).step (n := k+2) (h := h) hl hu hM2 hγ hlo hhi (Or.inr ⟨by omega, ?_⟩) (dl _ (by omega))
        (dl _ (by omega))
      interval_cases k
      · exact Or.inr ⟨by norm_num, C.s2⟩
      · exact Or.inr ⟨by norm_num, C.s3⟩
      · exact Or.inl C.s4
      · exact Or.inl C.s5
      · exact Or.inl C.s6
    · rw [min_eq_right (by omega)]
      exact (C.sn 4 (by norm_num)).step (n := n) (h := h) hl hu hM2 hγ hlo hhi
        (Or.inr ⟨by omega, Or.inl C.s6⟩) (dl6 (by omega)) (dl7 (by omega))
  · simpa using C.V2
  · intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, ite_false]
    rcases Nat.lt_or_ge n 6 with h6 | h6
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 4, n = k+2 := ⟨n-2, by omega, by omega⟩
      rw [min_eq_left (by omega)]
      simp only [show k+2 ≤ 6 by omega, show k+2+1 ≤ 6 by omega, ite_true]
      exact C.Vn k hk
    · rw [min_eq_right h6]
      simp only [show ¬ n+1 ≤ 6 by omega, ite_false]
      have hle : (if n ≤ 6 then V n else v) ≤ v := by
        split_ifs with h
        · obtain rfl : n = 6 := by omega
          exact C.Vv 4 (by norm_num)
        · exact le_rfl
      generalize (if n ≤ 6 then V n else v) = V0 at hle
      have h1 := mul_le_mul_of_nonneg_left hle hγ
      rcases C.last with h2 | h2
      · left; linarith
      · right; linarith
  · intro n hn
    split_ifs with h
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 5, n = k+2 := ⟨n-2, by omega, by omega⟩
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

end Weight

end CellPart

section CellsPart

/-!
## The intervals

Generated by `tests/cells.py`. Every number is rational, and every inequality is checked by `norm_num`.
-/

namespace Weight

/-- Proves all conditions of one interval. -/
macro "cell_tac" : tactic => `(tactic| (
  constructor
  case lt => norm_num
  case d0 => norm_num
  case dn => intro n hn; interval_cases n <;> constructor <;> norm_num
  case base => constructor <;> norm_num
  case one => norm_num
  case s1 => rfl
  case s2 => rfl
  case s3 => rfl
  case s4 => rfl
  case s5 => rfl
  case s6 => rfl
  case st => constructor <;> norm_num
  case sn => intro n hn; interval_cases n <;> constructor <;> norm_num
  case V2 => norm_num
  case Vn =>
    intro n hn
    interval_cases n <;> first | (left; norm_num; done) | (right; norm_num; done)
  case Vv => intro n hn; interval_cases n <;> norm_num
  case last => first | (left; norm_num; done) | (right; norm_num; done)
  case v_nonneg => norm_num))

theorem cell1 : Cell (569/1000) (287/500) (3077/100000) (3819/10000) (23149/25000) (2311/25000) (6941/20000)
    (fun | 0 => 287/500 | 1 => 7113/50000 | 2 => 2167/50000 | 3 => 697/50000 | 4 => 57/12500 | 5 => 3/2000 | 6 => 1/2000 | 7 => 17/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 37573/50000 | 2 => 81181/100000 | 3 => 41583/50000 | 4 => 4191/5000 | 5 => 16807/20000 | 6 => 42053/50000 | _ => 0)
    (fun | 1 => 58/3125 | 2 => 1537/100000 | 3 => 287/20000 | 4 => 701/50000 | 5 => 1391/100000 | 6 => 347/25000 | _ => 0)
    (fun | 1 => 2923/100000 | 2 => 7519/100000 | 3 => 3239/100000 | 4 => 2477/100000 | 5 => 1623/100000 | 6 => 42/3125 | _ => 0)
    (fun | 1 => 439/50000 | 2 => 2349/100000 | 3 => 1023/100000 | 4 => 783/100000 | 5 => 53/10000 | 6 => 447/100000 | _ => 0)
    (fun | 2 => 439/50000 | 3 => 2959/100000 | 4 => 3077/100000 | 5 => 2919/100000 | 6 => 2557/100000 | _ => 0) := by
  cell_tac

theorem cell2 : Cell (287/500) (5789/10000) (891/25000) (3819/10000) (11681/12500) (4451/50000) (17553/50000)
    (fun | 0 => 5789/10000 | 1 => 14531/100000 | 2 => 1123/25000 | 3 => 367/25000 | 4 => 61/12500 | 5 => 41/25000 | 6 => 11/20000 | 7 => 19/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 38067/50000 | 2 => 41217/50000 | 3 => 42271/50000 | 4 => 2664/3125 | 5 => 21371/25000 | 6 => 21391/25000 | _ => 0)
    (fun | 1 => 429/20000 | 2 => 361/20000 | 3 => 339/20000 | 4 => 1659/100000 | 5 => 1647/100000 | 6 => 1643/100000 | _ => 0)
    (fun | 1 => 883/25000 | 2 => 1661/20000 | 3 => 3871/100000 | 4 => 3083/100000 | 5 => 1087/50000 | 6 => 467/25000 | _ => 0)
    (fun | 1 => 537/50000 | 2 => 2597/100000 | 3 => 121/10000 | 4 => 959/100000 | 5 => 687/100000 | 6 => 119/20000 | _ => 0)
    (fun | 2 => 537/50000 | 3 => 419/12500 | 4 => 891/25000 | 5 => 1731/50000 | 6 => 1559/50000 | _ => 0) := by
  cell_tac

theorem cell3 : Cell (5789/10000) (1459/2500) (101/2500) (3819/10000) (4713/5000) (1071/12500) (35489/100000)
    (fun | 0 => 1459/2500 | 1 => 14827/100000 | 2 => 581/12500 | 3 => 771/50000 | 4 => 521/100000 | 5 => 177/100000 | 6 => 61/100000 | 7 => 21/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 77113/100000 | 2 => 41841/50000 | 3 => 17183/20000 | 4 => 3467/4000 | 5 => 17387/20000 | 6 => 43511/50000 | _ => 0)
    (fun | 1 => 1209/50000 | 2 => 1029/50000 | 3 => 1939/100000 | 4 => 1899/100000 | 5 => 943/50000 | 6 => 1881/100000 | _ => 0)
    (fun | 1 => 4107/100000 | 2 => 283/3125 | 3 => 447/10000 | 4 => 1829/50000 | 5 => 84/3125 | 6 => 59/2500 | _ => 0)
    (fun | 1 => 631/50000 | 2 => 2837/100000 | 3 => 139/10000 | 4 => 1129/100000 | 5 => 209/25000 | 6 => 737/100000 | _ => 0)
    (fun | 2 => 631/50000 | 3 => 3733/100000 | 4 => 101/2500 | 5 => 3997/100000 | 6 => 3673/100000 | _ => 0) := by
  cell_tac

theorem cell4 : Cell (1459/2500) (2941/5000) (1131/25000) (3819/10000) (11881/12500) (4127/50000) (1793/5000)
    (fun | 0 => 2941/5000 | 1 => 189/1250 | 2 => 1201/25000 | 3 => 1617/100000 | 4 => 111/20000 | 5 => 6/3125 | 6 => 67/100000 | 7 => 3/12500 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 78057/100000 | 2 => 84893/100000 | 3 => 43627/50000 | 4 => 8807/10000 | 5 => 88353/100000 | 6 => 1769/2000 | _ => 0)
    (fun | 1 => 671/25000 | 2 => 2303/100000 | 3 => 68/3125 | 4 => 533/25000 | 5 => 2117/100000 | 6 => 66/3125 | _ => 0)
    (fun | 1 => 146/3125 | 2 => 4899/50000 | 3 => 5061/100000 | 4 => 2113/50000 | 5 => 799/25000 | 6 => 1421/50000 | _ => 0)
    (fun | 1 => 29/2000 | 2 => 1539/50000 | 3 => 157/10000 | 4 => 13/1000 | 5 => 987/100000 | 6 => 879/100000 | _ => 0)
    (fun | 2 => 29/2000 | 3 => 2059/50000 | 4 => 1131/25000 | 5 => 4359/100000 | 6 => 3857/100000 | _ => 0) := by
  cell_tac

theorem cell5 : Cell (2941/5000) (2963/5000) (4997/100000) (3819/10000) (95797/100000) (7947/100000) (36213/100000)
    (fun | 0 => 2963/5000 | 1 => 7701/50000 | 2 => 4957/100000 | 3 => 423/25000 | 4 => 589/100000 | 5 => 207/100000 | 6 => 73/100000 | 7 => 13/50000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 78993/100000 | 2 => 86097/100000 | 3 => 88587/100000 | 4 => 44731/50000 | 5 => 11221/12500 | 6 => 22469/25000 | _ => 0)
    (fun | 1 => 367/12500 | 2 => 2533/100000 | 3 => 2397/100000 | 4 => 47/2000 | 5 => 2333/100000 | 6 => 2327/100000 | _ => 0)
    (fun | 1 => 1041/20000 | 2 => 1313/12500 | 3 => 281/5000 | 4 => 2381/50000 | 5 => 459/12500 | 6 => 329/10000 | _ => 0)
    (fun | 1 => 1631/100000 | 2 => 331/10000 | 3 => 1743/100000 | 4 => 183/12500 | 5 => 113/10000 | 6 => 507/50000 | _ => 0)
    (fun | 2 => 1631/100000 | 3 => 1123/25000 | 4 => 4997/100000 | 5 => 457/10000 | 6 => 3943/100000 | _ => 0) := by
  cell_tac

theorem cell6 : Cell (2963/5000) (5969/10000) (1377/25000) (3783/10000) (97199/100000) (8019/100000) (36717/100000)
    (fun | 0 => 5969/10000 | 1 => 15681/100000 | 2 => 5109/100000 | 3 => 1767/100000 | 4 => 623/100000 | 5 => 111/50000 | 6 => 79/100000 | 7 => 29/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 19973/25000 | 2 => 43631/50000 | 3 => 89883/100000 | 4 => 90817/100000 | 5 => 91149/100000 | 6 => 22817/25000 | _ => 0)
    (fun | 1 => 159/5000 | 2 => 689/25000 | 3 => 2611/100000 | 4 => 16/625 | 5 => 1271/50000 | 6 => 317/12500 | _ => 0)
    (fun | 1 => 5771/100000 | 2 => 5621/50000 | 3 => 6209/100000 | 4 => 333/6250 | 5 => 2089/50000 | 6 => 471/12500 | _ => 0)
    (fun | 1 => 1851/100000 | 2 => 113/3125 | 3 => 1963/100000 | 4 => 1669/100000 | 5 => 1309/100000 | 6 => 1181/100000 | _ => 0)
    (fun | 2 => 1851/100000 | 3 => 311/6250 | 4 => 1377/25000 | 5 => 4989/100000 | 6 => 4291/100000 | _ => 0) := by
  cell_tac

theorem cell7 : Cell (5969/10000) (601/1000) (797/12500) (3687/10000) (24943/25000) (8697/100000) (18743/50000)
    (fun | 0 => 601/1000 | 1 => 3987/25000 | 2 => 5257/100000 | 3 => 1841/100000 | 4 => 329/50000 | 5 => 237/100000 | 6 => 43/50000 | 7 => 1/3125 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 80781/100000 | 2 => 88417/100000 | 3 => 91171/100000 | 4 => 18433/20000 | 5 => 23131/25000 | 6 => 46327/50000 | _ => 0)
    (fun | 1 => 3411/100000 | 2 => 593/20000 | 3 => 2811/100000 | 4 => 689/25000 | 5 => 171/6250 | 6 => 2729/100000 | _ => 0)
    (fun | 1 => 3191/50000 | 2 => 2403/20000 | 3 => 3419/50000 | 4 => 371/6250 | 5 => 2361/50000 | 6 => 4287/100000 | _ => 0)
    (fun | 1 => 67/3125 | 2 => 203/5000 | 3 => 2271/100000 | 4 => 61/3125 | 5 => 1553/100000 | 6 => 1411/100000 | _ => 0)
    (fun | 2 => 67/3125 | 3 => 1417/25000 | 4 => 797/12500 | 5 => 5879/100000 | 6 => 321/6250 | _ => 0) := by
  cell_tac

theorem cell8 : Cell (601/1000) (6049/10000) (3669/50000) (897/2500) (20499/20000) (9421/100000) (1196/3125)
    (fun | 0 => 6049/10000 | 1 => 3241/20000 | 2 => 5401/100000 | 3 => 957/50000 | 4 => 693/100000 | 5 => 253/100000 | 6 => 93/100000 | 7 => 7/20000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 20409/25000 | 2 => 89533/100000 | 3 => 46209/50000 | 4 => 93473/100000 | 5 => 93859/100000 | 6 => 47/50 | _ => 0)
    (fun | 1 => 3629/100000 | 2 => 1581/50000 | 3 => 1499/50000 | 4 => 147/5000 | 5 => 1459/50000 | 6 => 291/10000 | _ => 0)
    (fun | 1 => 6981/100000 | 2 => 12771/100000 | 3 => 7453/100000 | 4 => 1633/25000 | 5 => 5257/100000 | 6 => 4793/100000 | _ => 0)
    (fun | 1 => 123/5000 | 2 => 2273/50000 | 3 => 1303/50000 | 4 => 113/5000 | 5 => 1821/100000 | 6 => 1661/100000 | _ => 0)
    (fun | 2 => 123/5000 | 3 => 6429/100000 | 4 => 3669/50000 | 5 => 6873/100000 | 6 => 6087/100000 | _ => 0) := by
  cell_tac

theorem cell9 : Cell (6049/10000) (3043/5000) (263/3125) (697/2000) (52703/50000) (10199/100000) (39081/100000)
    (fun | 0 => 3043/5000 | 1 => 329/2000 | 2 => 5539/100000 | 3 => 397/20000 | 4 => 727/100000 | 5 => 269/100000 | 6 => 1/1000 | 7 => 19/50000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 10307/12500 | 2 => 90607/100000 | 3 => 46811/50000 | 4 => 47369/50000 | 5 => 95151/100000 | 6 => 11913/12500 | _ => 0)
    (fun | 1 => 1917/50000 | 2 => 1673/50000 | 3 => 1587/50000 | 4 => 3111/100000 | 5 => 193/6250 | 6 => 3079/100000 | _ => 0)
    (fun | 1 => 7569/100000 | 2 => 13509/100000 | 3 => 1611/20000 | 4 => 1423/20000 | 5 => 5781/100000 | 6 => 5289/100000 | _ => 0)
    (fun | 1 => 1403/50000 | 2 => 127/2500 | 3 => 93/3125 | 4 => 13/500 | 5 => 423/20000 | 6 => 1937/100000 | _ => 0)
    (fun | 2 => 1403/50000 | 3 => 3637/50000 | 4 => 263/3125 | 5 => 1599/20000 | 6 => 3583/50000 | _ => 0) := by
  cell_tac

theorem cell10 : Cell (3043/5000) (3061/5000) (1937/20000) (1687/5000) (108643/100000) (2769/25000) (4993/12500)
    (fun | 0 => 3061/5000 | 1 => 1669/10000 | 2 => 1419/25000 | 3 => 257/12500 | 4 => 761/100000 | 5 => 71/25000 | 6 => 107/100000 | 7 => 41/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 16647/20000 | 2 => 18327/20000 | 3 => 94779/100000 | 4 => 95957/100000 | 5 => 48199/50000 | 6 => 96563/100000 | _ => 0)
    (fun | 1 => 2017/50000 | 2 => 141/4000 | 3 => 209/6250 | 4 => 3277/100000 | 5 => 813/25000 | 6 => 1621/50000 | _ => 0)
    (fun | 1 => 327/4000 | 2 => 7131/50000 | 3 => 271/3125 | 4 => 241/3125 | 5 => 1579/25000 | 6 => 2899/50000 | _ => 0)
    (fun | 1 => 3203/100000 | 2 => 57/1000 | 3 => 3407/100000 | 4 => 599/20000 | 5 => 2457/100000 | 6 => 1129/50000 | _ => 0)
    (fun | 2 => 3203/100000 | 3 => 8259/100000 | 4 => 1937/20000 | 5 => 373/4000 | 6 => 8453/100000 | _ => 0) := by
  cell_tac

theorem cell11 : Cell (3061/5000) (1231/2000) (693/6250) (3259/10000) (112109/100000) (11993/100000) (4083/10000)
    (fun | 0 => 1231/2000 | 1 => 1057/6250 | 2 => 5803/100000 | 3 => 2123/100000 | 4 => 397/50000 | 5 => 3/1000 | 6 => 57/50000 | 7 => 11/25000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 84007/100000 | 2 => 46327/50000 | 3 => 23981/25000 | 4 => 97163/100000 | 5 => 3051/3125 | 6 => 97809/100000 | _ => 0)
    (fun | 1 => 4213/100000 | 2 => 737/20000 | 3 => 1747/50000 | 4 => 107/3125 | 5 => 3397/100000 | 6 => 3387/100000 | _ => 0)
    (fun | 1 => 8751/100000 | 2 => 14973/100000 | 3 => 1157/12500 | 4 => 207/2500 | 5 => 6827/100000 | 6 => 6281/100000 | _ => 0)
    (fun | 1 => 227/6250 | 2 => 3189/50000 | 3 => 1939/50000 | 4 => 857/25000 | 5 => 1417/50000 | 6 => 2611/100000 | _ => 0)
    (fun | 2 => 227/6250 | 3 => 292/3125 | 4 => 693/6250 | 5 => 10807/100000 | 6 => 9897/100000 | _ => 0) := by
  cell_tac

theorem cell12 : Cell (1231/2000) (1237/2000) (6337/50000) (157/500) (115833/100000) (12971/100000) (2087/5000)
    (fun | 0 => 1237/2000 | 1 => 8557/50000 | 2 => 5921/100000 | 3 => 1093/50000 | 4 => 413/50000 | 5 => 63/20000 | 6 => 121/100000 | 7 => 47/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 84721/100000 | 2 => 93597/100000 | 3 => 24247/25000 | 4 => 24571/25000 | 5 => 4939/5000 | 6 => 9897/10000 | _ => 0)
    (fun | 1 => 7/160 | 2 => 3829/100000 | 3 => 363/10000 | 4 => 711/20000 | 5 => 3527/100000 | 6 => 879/25000 | _ => 0)
    (fun | 1 => 9313/100000 | 2 => 7829/50000 | 3 => 9823/100000 | 4 => 8833/100000 | 5 => 1831/25000 | 6 => 6751/100000 | _ => 0)
    (fun | 1 => 4107/100000 | 2 => 3569/50000 | 3 => 551/12500 | 4 => 783/20000 | 5 => 1629/50000 | 6 => 3009/100000 | _ => 0)
    (fun | 2 => 4107/100000 | 3 => 10567/100000 | 4 => 6337/50000 | 5 => 12493/100000 | 6 => 11547/100000 | _ => 0) := by
  cell_tac

theorem cell13 : Cell (1237/2000) (6213/10000) (1463/10000) (3007/10000) (751/625) (441/3125) (8549/20000)
    (fun | 0 => 6213/10000 | 1 => 2163/12500 | 2 => 377/6250 | 3 => 449/20000 | 4 => 171/20000 | 5 => 329/100000 | 6 => 127/100000 | 7 => 49/100000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 85371/100000 | 2 => 94461/100000 | 3 => 19593/20000 | 4 => 49659/50000 | 5 => 99839/100000 | 6 => 100041/100000 | _ => 0)
    (fun | 1 => 4527/100000 | 2 => 3963/100000 | 3 => 939/25000 | 4 => 3677/100000 | 5 => 3647/100000 | 6 => 909/25000 | _ => 0)
    (fun | 1 => 619/6250 | 2 => 8179/50000 | 3 => 1041/10000 | 4 => 9403/100000 | 5 => 1961/25000 | 6 => 1811/25000 | _ => 0)
    (fun | 1 => 117/2500 | 2 => 8063/100000 | 3 => 5059/100000 | 4 => 141/3125 | 5 => 1891/50000 | 6 => 1751/50000 | _ => 0)
    (fun | 2 => 117/2500 | 3 => 377/3125 | 4 => 1463/10000 | 5 => 2917/20000 | 6 => 13611/100000 | _ => 0) := by
  cell_tac

theorem cell14 : Cell (6213/10000) (6237/10000) (17027/100000) (1433/5000) (31241/25000) (7669/50000) (21901/50000)
    (fun | 0 => 6237/10000 | 1 => 4367/25000 | 2 => 383/6250 | 3 => 2297/100000 | 4 => 881/100000 | 5 => 341/100000 | 6 => 133/100000 | 7 => 13/25000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 85991/100000 | 2 => 47641/50000 | 3 => 24723/25000 | 4 => 100297/100000 | 5 => 100843/100000 | 6 => 20211/20000 | _ => 0)
    (fun | 1 => 4653/100000 | 2 => 2037/50000 | 3 => 3859/100000 | 4 => 1889/50000 | 5 => 1873/50000 | 6 => 1867/50000 | _ => 0)
    (fun | 1 => 10473/100000 | 2 => 17017/100000 | 3 => 1371/12500 | 4 => 2487/25000 | 5 => 8341/100000 | 6 => 7721/100000 | _ => 0)
    (fun | 1 => 533/10000 | 2 => 1141/12500 | 3 => 5813/100000 | 4 => 1041/20000 | 5 => 4391/100000 | 6 => 4079/100000 | _ => 0)
    (fun | 2 => 533/10000 | 3 => 6899/50000 | 4 => 8449/50000 | 5 => 17027/100000 | 6 => 16033/100000 | _ => 0) := by
  cell_tac

theorem cell15 : Cell (6237/10000) (391/625) (19881/100000) (1359/5000) (65133/50000) (3331/20000) (22451/50000)
    (fun | 0 => 391/625 | 1 => 8799/50000 | 2 => 1241/20000 | 3 => 1169/50000 | 4 => 451/50000 | 5 => 11/3125 | 6 => 69/50000 | 7 => 27/50000 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 43267/50000 | 2 => 47999/50000 | 3 => 99699/100000 | 4 => 101147/100000 | 5 => 101713/100000 | 6 => 20387/20000 | _ => 0)
    (fun | 1 => 19/400 | 2 => 2079/50000 | 3 => 1969/50000 | 4 => 3853/100000 | 5 => 3821/100000 | 6 => 119/3125 | _ => 0)
    (fun | 1 => 5509/50000 | 2 => 8813/50000 | 3 => 11493/100000 | 4 => 5231/50000 | 5 => 8819/100000 | 6 => 409/5000 | _ => 0)
    (fun | 1 => 759/12500 | 2 => 5179/50000 | 3 => 669/10000 | 4 => 6013/100000 | 5 => 5109/100000 | 6 => 4759/100000 | _ => 0)
    (fun | 2 => 759/12500 | 3 => 15811/100000 | 4 => 4883/25000 | 5 => 19881/100000 | 6 => 18887/100000 | _ => 0) := by
  cell_tac

theorem cell16 : Cell (391/625) (1567/2500) (5669/25000) (1293/5000) (33811/25000) (8917/50000) (45879/100000)
    (fun | 0 => 1567/2500 | 1 => 221/1250 | 2 => 3127/50000 | 3 => 473/20000 | 4 => 229/25000 | 5 => 179/50000 | 6 => 141/100000 | 7 => 7/12500 | _ => 0)
    (fun | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0)
    (fun | 1 => 86981/100000 | 2 => 4829/5000 | 3 => 100349/100000 | 4 => 10183/10000 | 5 => 25603/25000 | 6 => 1283/1250 | _ => 0)
    (fun | 1 => 961/20000 | 2 => 841/20000 | 3 => 3981/100000 | 4 => 779/20000 | 5 => 3861/100000 | 6 => 481/12500 | _ => 0)
    (fun | 1 => 2863/25000 | 2 => 4523/25000 | 3 => 372/3125 | 4 => 679/6250 | 5 => 4597/50000 | 6 => 267/3125 | _ => 0)
    (fun | 1 => 6783/100000 | 2 => 11551/100000 | 3 => 1887/25000 | 4 => 6803/100000 | 5 => 1453/25000 | 6 => 1357/25000 | _ => 0)
    (fun | 2 => 6783/100000 | 3 => 711/4000 | 4 => 22101/100000 | 5 => 5669/25000 | 6 => 21693/100000 | _ => 0) := by
  cell_tac

end Weight

end CellsPart
