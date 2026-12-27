import Activity.RingStep
import Activity.RingAvoid
import Activity.Newton
import Activity.Scalar
import Mathlib.Tactic

/-!
# The polynomial step from `r = 1/2` up to the threshold

Here `1/2 ≤ r` and `rate (r/(1-r)) ≤ log (1 + r/(1-r))`, that is, activity from `2` up to
`3.0708...`. The threshold is below `r = 0.5695`. All numerical statements are proved at this point
and hold below it by monotonicity.
-/

open Finset NTSign NTCoeff
namespace Neutral

/-! ### Numerical statements -/

/-- The threshold in terms of `r`. -/
theorem upper_bound {r : ℝ} (hr : 0 < r) (h1 : r < 1)
    (h : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) : r ≤ 1139/2000 := by
  by_contra hn
  push Not at hn
  obtain ⟨s0, -, hs⟩ := NTUpper.infinite_threshold
  have h2 := (hs _ (div_pos hr (sub_pos.mpr h1))).2.mp h
  have h3 : (1139/861 : ℝ) < r/(1-r) := by
    rw [lt_div_iff₀ (sub_pos.mpr h1)]; linarith
  have h4 := (hs (1139/861) (by norm_num)).2.mpr (h3.le.trans h2)
  rw [Real.le_log_iff_exp_le (by norm_num)] at h4
  have h5 := (Real.sum_le_exp_of_nonneg (x := 1139/861*(1+1139/861)/(1+2*(1139/861)))
    (by norm_num) 9).trans h4
  norm_num [sum_range_succ, Nat.factorial] at h5

theorem del_mono {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (n : ℕ) : del r n ≤ del r' n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h0 := del_pos hr n
    have h0' := del_pos (hr.trans_le h) n
    have hr' := hr.trans_le h
    have e : r * del r n ≤ r' * del r' n := mul_le_mul h ih h0.le hr'.le
    rw [del, del, div_le_div_iff₀ (by positivity) (by positivity)]
    have : r * (r * del r n) * (1 + r' * del r' n) ≤ r' * (r' * del r' n) * (1 + r * del r n) := by
      have e2 : r * del r n * (1 + r' * del r' n) ≤ r' * del r' n * (1 + r * del r n) := by linarith
      have p : 0 ≤ r * del r n * (1 + r' * del r' n) := by positivity
      calc _ = r * (r * del r n * (1 + r' * del r' n)) := by ring
        _ ≤ r' * (r' * del r' n * (1 + r * del r n)) := mul_le_mul h e2 p hr'.le
        _ = _ := by ring
    linarith

theorem del_succ_le {r : ℝ} (hr : 0 < r) (n : ℕ) : del r (n+1) ≤ r^2 * del r n := by
  have := del_pos hr n
  rw [del]
  exact div_le_self (by positivity) (by nlinarith)

/-- Numbers used below, for `1/2 ≤ r ≤ 0.5695`. -/
theorem upper_del {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    del r 1 ≤ 14/100 ∧ del r 2 ≤ 42/1000 ∧ del r 3 ≤ 133/10000 ∧ del r 4 ≤ 435/100000 := by
  have h0 : 0 < r := by linarith
  refine ⟨(del_mono h0 h 1).trans ?_, (del_mono h0 h 2).trans ?_, (del_mono h0 h 3).trans ?_,
    (del_mono h0 h 4).trans ?_⟩ <;> norm_num [del]

theorem upper_sq {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    1/4 ≤ r^2 ∧ r^2 ≤ 3244/10000 ∧ 457/10000 ≤ (1-r)*((1-r)-r^2) := by
  have h2 : r^2 ≤ 3244/10000 := by nlinarith
  have h3 : r^2 ≤ (1139/2000)^2 := pow_le_pow_left₀ (by linarith) h 2
  refine ⟨by nlinarith, h2, ?_⟩
  have := mul_le_mul (show (861/2000 : ℝ) ≤ 1-r by linarith)
    (show (861/2000 - (1139/2000)^2 : ℝ) ≤ (1-r)-r^2 by linarith) (by norm_num) (by linarith)
  norm_num at this ⊢
  linarith

theorem num_two {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    r*0 + 6/5*r^2*del r 2 ≤ 2*((1-r)*((1-r)-r^2))/(2:ℕ) := by
  obtain ⟨-, d2, -, -⟩ := upper_del hr h
  obtain ⟨-, q, m⟩ := upper_sq hr h
  have := mul_le_mul q d2 (del_pos (by linarith) 2).le (by norm_num)
  push_cast
  linarith

theorem num_four {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    r*((1+r^2)/r*del r 3) + 6/5*r^2*del r 4 ≤ 2*((1-r)*((1-r)-r^2))/(4:ℕ) := by
  have h0 : 0 < r := by linarith
  obtain ⟨-, -, d3, d4⟩ := upper_del hr h
  obtain ⟨-, q, m⟩ := upper_sq hr h
  have h3 := mul_le_mul q d3 (del_pos h0 3).le (by norm_num)
  have h4 := mul_le_mul q d4 (del_pos h0 4).le (by norm_num)
  have e : r*((1+r^2)/r*del r 3) = del r 3 + r^2*del r 3 := by field_simp
  rw [e]
  push_cast
  linarith

theorem num_many {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) {n : ℕ} (hn : 4 ≤ n) :
    r*(2*((1+r^2)/r*del r n)) + 6/5*r^2*del r (n+1) ≤ 2*((1-r)*((1-r)-r^2))/(n+1:ℕ) := by
  have h0 : 0 < r := by linarith
  obtain ⟨-, -, -, d4⟩ := upper_del hr h
  obtain ⟨q0, q, m⟩ := upper_sq hr h
  have key : ((n:ℝ)+1) * del r n ≤ 2175/100000 := by
    induction n, hn using Nat.le_induction with
    | base => push_cast; linarith
    | succ n hn ih =>
      have hd := del_pos h0 n
      have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
      have h1 := del_succ_le h0 n
      have h2 : ((n:ℝ)+2) * r^2 ≤ (n:ℝ)+1 := by nlinarith
      calc (((n+1:ℕ):ℝ)+1) * del r (n+1) ≤ ((n:ℝ)+2) * (r^2 * del r n) := by
            push_cast
            rw [show (n:ℝ)+1+1 = n+2 by ring]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (((n:ℝ)+2) * r^2) * del r n := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h2 hd.le).trans ih
  have hn0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have e : r*(2*((1+r^2)/r*del r n)) = (2+2*r^2)*del r n := by field_simp
  rw [e]
  push_cast
  rw [le_div_iff₀ hn0]
  have hd := del_pos h0 n
  have h1 := mul_le_mul_of_nonneg_left (del_succ_le h0 n) (show 0 ≤ 6/5*r^2 by positivity)
  have h2 : (2+2*r^2) + 6/5*r^2*r^2 ≤ 3 := by nlinarith
  have h3 : ((2+2*r^2)*del r n + 6/5*r^2*del r (n+1)) ≤ 3 * del r n := by
    have := mul_le_mul_of_nonneg_right h2 hd.le
    linarith
  have := mul_le_mul_of_nonneg_right h3 hn0.le
  linarith

/-- The gain `(1-r) (r - del r n)` against the correction. -/
theorem gain_del {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    (∀ n, 1 ≤ n → del r n ≤ (1-r)*(r - del r n)) ∧
    ∀ n, 2 ≤ n → 2 * del r n ≤ (1-r)*(r - del r n) := by
  have h0 : 0 < r := by linarith
  obtain ⟨d1, d2, -, -⟩ := upper_del hr h
  have anti := del_anti h0 (by linarith)
  have hq : (861/2000)*r ≤ (1-r)*r := by nlinarith
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 := (anti hn).trans d1
    have hp := del_pos h0 n
    have h3 := mul_le_mul h1 (show 2-r ≤ 3/2 by linarith) (by linarith) (by norm_num)
    linarith
  · have h1 := (anti hn).trans d2
    have hp := del_pos h0 n
    nlinarith

/-! ### The tail -/

variable {ι : Type*} [DecidableEq ι]

/-- A better bound for the tail when at most `n` indices carry marks. -/
theorem tail_gain {p : ℝ} (hp : 0 < p) (hp2 : p^2 ≤ 1+p) (hL : rate p ≤ Real.log (1+p))
    {d : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) {q : ℝ} (hq : d 3 ≤ (1-q) * d 2)
    (hd : ∀ j, 3 ≤ j → j < n → d (j+1) ≤ d j) (h0 : 0 ≤ d n) :
    ∑ j ∈ Icc 2 n, fac p j * bracket p j * d j ≤ q * (fac p 2 * bracket p 2 * d 2) := by
  set e2 := fac p 2 * bracket p 2 with he2
  have e2neg : e2 ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (fac_pos hp 2).le ?_
    unfold bracket; norm_num; linarith
  have split (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℝ) :
      ∑ j ∈ Icc 2 k, f j = f 2 + ∑ j ∈ Icc 3 k, f j := by
    rw [← Finset.insert_Icc_succ_left_eq_Icc hk, sum_insert (by simp)]
    rfl
  have e (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℝ) :
      ∑ j ∈ Icc 3 k, (fac p j * bracket p j + if j = 3 then e2 else 0) * f j =
        ∑ j ∈ Icc 3 k, fac p j * bracket p j * f j + e2 * f 3 := by
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq' (Icc 3 k) 3 (fun j => e2 * f j)]
    simp [hk]
  have h := NTAbel.decreasing_sum
    (fun j => fac p j * bracket p j + if j = 3 then e2 else 0) d (m := 3) (n := n)
    (fun k hk _ => by
      have h1 := prefix_neg hp hL (k := k) (by omega)
      have h2 := e k hk (fun _ => 1)
      simp only [mul_one] at h2
      rw [split k (by omega)] at h1
      rw [h2]
      linarith) hd h0
  rw [e n hn] at h
  rw [split n (by omega)]
  have := mul_le_mul_of_nonpos_left hq e2neg
  linarith

omit [DecidableEq ι] in
theorem coeff_support {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (W : Finset ι → ℝ)
    (j : ℕ) : coeff (s.filter fun i => 0 < u i) u W j = coeff s u W j := by
  refine sum_subset (powersetCard_mono (filter_subset _ _)) fun B hB hB' => ?_
  obtain ⟨hBs, hBj⟩ := mem_powersetCard.mp hB
  have : ¬ B ⊆ s.filter fun i => 0 < u i := fun h => hB' (mem_powersetCard.mpr ⟨h, hBj⟩)
  obtain ⟨i, hi, hi'⟩ := not_subset.mp this
  rw [mem_filter, not_and, not_lt] at hi'
  rw [prod_eq_zero hi (le_antisymm (hi' (hBs hi)) (hu i (hBs hi))), zero_mul]

variable {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}

theorem third_coeff {L : ℝ} (hL : 0 < L) (hs : 2 ≤ #s) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ L * W A) :
    (#s:ℝ) * (3 * coeff s u W 3) ≤ ((#s:ℝ) - 2) * (L * coeff s u W 2) := by
  rcases hs.eq_or_lt with h | h
  · rw [coeff_of_card_lt s u W (show #s < 3 by omega), ← h]; norm_num
  have hs' : (s.filter fun i => 0 < u i) ⊆ s := filter_subset _ _
  have := capped_contraction (card_le_card hs') (fun i hi => (mem_filter.mp hi).2)
    ((sum_le_sum_of_subset_of_nonneg hs' fun i hi _ => hu i hi).trans hm)
    (fun A hA => hw A (hA.trans hs')) hL
    (fun A hA i hi hiA => hd A (hA.trans hs') i (hs' hi) hiA) h
  rw [coeff_support hu, coeff_support hu] at this
  norm_num at this
  exact this

theorem rate_r {r : ℝ} (h1 : r < 1) (h0 : 0 < r) : rate (r/(1-r)) = r/(1-r^2) := by
  have : (1-r) ≠ 0 := by linarith
  have : (1+r) ≠ 0 := by linarith
  have h : 1 + r/(1-r) = 1/(1-r) := by field_simp; ring
  have h' : 1 + 2*(r/(1-r)) = (1+r)/(1-r) := by field_simp; ring
  have h'' : 1 - r^2 = (1-r)*(1+r) := by ring
  unfold rate
  rw [h, h', h'']
  field_simp

/-- The expansion with the gain in the quadratic term. -/
theorem up_tail {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hL : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) (hs : 2 ≤ #s)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A) :
    (1-r) * poly s u W r - poly s u W (-(1-r)) ≤ -r * coeff s u W 0 +
      (1-r)*(1+r) * coeff s u W 1 - 2*((1-r)*((1-r)-r^2))/#s * coeff s u W 2 := by
  have h0 : 0 < r := by linarith
  have ha : 0 < 1-r := by linarith
  have han := ha.ne'
  have hr2 : 0 < 1-r^2 := by nlinarith
  have hrn := hr2.ne'
  have hsn : (0:ℝ) < #s := by exact_mod_cast (by omega : 0 < #s)
  set p := r/(1-r) with hpdef
  have hp : 0 < p := by positivity
  have hv : 1+p = 1/(1-r) := by rw [hpdef]; field_simp; ring
  have hv' : 1/(1+p) = 1-r := by rw [hv]; field_simp
  have hp2 : p^2 ≤ 1+p := by
    rw [hv, hpdef, div_pow, div_le_div_iff₀ (by positivity) ha]; nlinarith
  have hrate : rate p = r/(1-r^2) := rate_r (by linarith) h0
  have hR : 0 < rate p := rate_pos hp
  rw [← hrate] at hd
  have desc := factorial_descent hu hm hw hR hd
  have third := third_coeff hR hs hu hm hw hd
  have h3 : D s u W p 3 ≤ (1 - 2/#s) * D s u W p 2 := by
    unfold D
    norm_num [Nat.factorial]
    rw [div_le_iff₀ (by positivity)]
    have e : (1 - 2/(#s:ℝ)) * (coeff s u W 2 * 2 / rate p^2) * rate p^3 =
        2 * (((#s:ℝ)-2) * (rate p * coeff s u W 2)) / #s := by field_simp
    rw [e, le_div_iff₀ hsn]
    linarith
  have ht := tail_gain hp hp2 hL (d := D s u W p) (n := #s+2) (by omega) h3
    (fun j _ _ => (desc j).2) (desc _).1
  have hps := poly_sub s u W hp
  rw [hv', show 1-(1-r) = r by ring] at hps
  have hmul : (1-r) * poly s u W r - poly s u W (-(1-r)) =
      (1-r) * (poly s u W r - (1+p) * poly s u W (-(1-r))) := by
    rw [hv]; field_simp
  rw [hmul, hps]
  have h5 := mul_le_mul_of_nonneg_left ht ha.le
  have e2 : (1-r) * (2/#s * (fac p 2 * bracket p 2 * D s u W p 2)) =
      -(2*((1-r)*((1-r)-r^2))/#s * coeff s u W 2) := by
    have hx : x p ^ 2 * (1/rate p^2) = (1-r)^2 := by
      have : (1+2*p) ≠ 0 := by positivity
      have : (1+p) ≠ 0 := by positivity
      rw [← hv']
      unfold x rate
      field_simp
    have hb : bracket p 2 = -(((1-r)-r^2)/(1-r)^2) := by
      unfold bracket
      rw [hv, hpdef]
      field_simp
      ring
    have : fac p 2 * bracket p 2 * D s u W p 2 =
        (x p ^ 2 * (1/rate p^2)) * bracket p 2 * coeff s u W 2 := by
      unfold fac D
      norm_num [Nat.factorial]
      ring
    rw [this, hx, hb]
    field_simp
  have e1 : (1-r) * (p * (D s u W p 1 - D s u W p 0)) =
      -r * coeff s u W 0 + (1-r)*(1+r) * coeff s u W 1 := by
    have d0 : D s u W p 0 = coeff s u W 0 := by simp [D]
    have d1 : D s u W p 1 = coeff s u W 1 * ((1-r^2)/r) := by
      simp only [D, hrate]; norm_num
      field_simp
    rw [d0, d1, hpdef]
    field_simp
    ring
  linarith

/-- The total against its first three terms, and against the constant term. -/
theorem up_total {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A) :
    poly s u W r ≤ coeff s u W 0 + r * coeff s u W 1 + 6/5*r^2 * coeff s u W 2 ∧
      poly s u W r ≤ 2 * coeff s u W 0 := by
  set c := coeff s u W with hc
  have h0 : 0 < r := by linarith
  obtain ⟨-, q, -⟩ := upper_sq hr hr1
  have hr2 : 0 < 1-r^2 := by linarith
  have hL : 0 < r/(1-r^2) := by positivity
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ r/(1-r^2) * c j := contraction hu hm hw hL.le hd j
  have hLr : r/(1-r^2) * r ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr2]; nlinarith
  have step (j k : ℕ) (hk : k ≤ j) : ((k:ℝ)+1) * (c (j+1) * r^(j+1)) ≤ 1/2 * (c j * r^j) := by
    have hk' : (k:ℝ) ≤ j := by exact_mod_cast hk
    have hp : 0 < r^j := by positivity
    calc ((k:ℝ)+1) * (c (j+1) * r^(j+1)) ≤ ((j:ℝ)+1) * (c (j+1) * r^(j+1)) := by
          have := hc0 (j+1); gcongr
      _ = ((j:ℝ)+1) * c (j+1) * r^(j+1) := by ring
      _ ≤ r/(1-r^2) * c j * r^(j+1) := mul_le_mul_of_nonneg_right (hcon j) (by positivity)
      _ = (r/(1-r^2) * r) * (c j * r^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLr (mul_nonneg (hc0 j) hp.le)
  have hf (j : ℕ) : 0 ≤ c j * r^j := mul_nonneg (hc0 j) (by positivity)
  constructor
  · have g := geom_part (f := fun j => c j * r^j) (q := 1/6) (k := 2) (N := #s+3) hf
      (fun j hj => by have := step j 2 hj; norm_num at this; linarith) (by omega)
    rw [poly_eq, ← sum_range_add_sum_Ico _ (show 2 ≤ #s+3 by omega)]
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
    linarith
  · have g := geom_part (f := fun j => c j * r^j) (q := 1/2) (k := 0) (N := #s+3) hf
      (fun j _ => by have := step j 0 (Nat.zero_le _); norm_num at this; linarith) (Nat.zero_le _)
    rw [poly_eq, range_eq_Ico]
    simp only [pow_zero, mul_one] at g
    linarith

/-- From the bound at the vacancy weights without marks to the ratio. -/
theorem up_last {r d H : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A)
    (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hdr : d ≤ r)
    (main : ((1-r) + d*H) * poly s u W r - poly s u W (-(1-r)) ≤
      -(1-((1-r) + d*H)) * (1 - ∑ i ∈ s, u i) * coeff s u W 0) :
    ((1-r) + d*H + (1-r)*(r-d)*(1 - ∑ i ∈ s, u i)) * poly s u W r ≤ poly s u W (-(1-r)) := by
  have ht := (up_total hr hr1 hu hm hw hd).2
  have c0 := coeff_nonneg hu hw 0
  have hσ := sub_nonneg.mpr hm
  have h1 : (1-r) * poly s u W r ≤ coeff s u W 0 := by
    have := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-r by linarith)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hdr) hσ)
  have h3 : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hσ c0)
  linarith

/-- **Polynomial step up to the threshold.** `Q` bounds the loss from deleting one row. -/
theorem up_poly {r d d' H Q : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hL : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) (hs : 2 ≤ #s)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hd0 : 0 ≤ d) (hd0' : 0 ≤ d') (hdr : d ≤ r)
    (hrel : d * (1/r + d') = r * d') (hQ : 0 ≤ Q)
    (main : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) ≤ Q * coeff s u W 2)
    (num : r*Q + 6/5*r^2*d ≤ 2*((1-r)*((1-r)-r^2))/#s) :
    ((1-r) + d*H + (1-r)*(r-d)*(1 - ∑ i ∈ s, u i)) * poly s u W r ≤ poly s u W (-(1-r)) := by
  refine up_last hr hr1 hu hm hw hd hH1 hd0 hdr ?_
  have h0 : 0 < r := by linarith
  set σ := ∑ i ∈ s, u i with hσ
  set c := coeff s u W with hc
  set A0 := (1-r) + d*H with hA0
  have hc0 (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hdH : d*H ≤ d := mul_le_of_le_one_right hd0 hH1
  have hdH0 : 0 ≤ d*H := mul_nonneg hd0 hH
  have hA2 : 0 ≤ 1 - A0 := by linarith
  have hA3 : 1 - A0 ≤ r := by linarith
  have e0 : c 0 = W ∅ := by simp [hc, coeff]
  have e1 : c 1 = ∑ i ∈ s, u i * W {i} := by simp [hc, coeff, powersetCard_one]
  have low : -(1-A0) * c 0 + (A0*r + (1-r)) * c 1 ≤ -(1-A0) * (1-σ) * c 0 + r*Q * c 2 := by
    have h1 : A0*r + (1-r) ≤ (1-A0) * (1/r - r + d'*H) := by
      have : (1-A0) * (1/r - r + d'*H) - (A0*r + (1-r)) = d*d'*(H*(1-H)) := by
        have hrr : r * (1/r) = 1 := by field_simp
        simp only [hA0]
        linear_combination (-H)*hrel + hrr
      have := mul_nonneg (mul_nonneg hd0 hd0') (mul_nonneg hH (sub_nonneg.mpr hH1))
      linarith
    have h3 : ∑ i ∈ s, u i * ((1/r - r + d'*H) * W {i} - W ∅) =
        (1/r - r + d'*H) * c 1 - σ * c 0 := by
      rw [e0, e1, hσ, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3] at main
    have h4 := mul_le_mul_of_nonneg_right h1 (hc0 1)
    have h5 := mul_le_mul_of_nonneg_left main hA2
    have h7 := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hQ (hc0 2))
    linarith
  have t1 := up_tail hr hr1 hL hs hu hm hw hd
  have t2 := mul_le_mul_of_nonneg_left (up_total hr hr1 hu hm hw hd).1 hdH0
  have t3 := mul_le_mul_of_nonneg_right num (hc0 2)
  have t4 : d*H * (6/5*r^2 * c 2) ≤ d * (6/5*r^2 * c 2) :=
    mul_le_mul_of_nonneg_right hdH (mul_nonneg (by positivity) (hc0 2))
  rw [← hc] at t1 t2
  linarith

/-! ### One and two rows -/

theorem one_scalar_up {r x u : ℝ} (hr : 0 < r) (h1 : r < 1) (hx0 : 0 ≤ x) (hx : x ≤ 2)
    (hu1 : u ≤ 1) (hux : u ≤ x) :
    ((1-r) + del r 1 * (min 1 (max (x-1) 0) * max (x-1) 0) + (1-r)*(r-del r 1) * (1-u)) *
      (1/r - r + r*x) ≤ 1/r - r + r*x - u := by
  have hy := del_one_mul hr hx
  have hd := del_pos hr 1
  have hrr : r * (1/r) = 1 := by field_simp
  have hN : 0 < 1/r - r + r*x := by
    have : 1 ≤ 1/r := by rw [le_div_iff₀ hr]; linarith
    nlinarith
  set N := 1/r - r + r*x with hNdef
  have hrN : r*N = 1 - r^2 + r^2*x := by rw [hNdef]; linear_combination hrr
  have hR : (r - del r 1) * N ≤ 1 := by
    have e : r - del r 1 = r/(1+r^2) := by rw [del_one hr]; field_simp; ring
    have hN2 : N ≤ (1+r^2)/r := by
      have : (1+r^2)/r = 1/r - r + r*2 := by field_simp; ring
      rw [this, hNdef]
      linarith [mul_le_mul_of_nonneg_left hx hr.le]
    rw [e]
    calc _ ≤ r/(1+r^2) * ((1+r^2)/r) := mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = 1 := by field_simp
  have hR2 := mul_le_mul_of_nonneg_left hR
    (mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hu1))
  set y := del r 1 * N with hydef
  have hy0 : 0 < y := mul_pos hd hN
  suffices h : u + y * (min 1 (max (x-1) 0) * max (x-1) 0) + (1-r)*(1-u) ≤ r*N by
    have : ((1-r) + del r 1 * (min 1 (max (x-1) 0) * max (x-1) 0) +
        (1-r)*(r-del r 1) * (1-u)) * N = N - r*N + y * (min 1 (max (x-1) 0) * max (x-1) 0) +
        (1-r)*(1-u)*((r-del r 1)*N) := by rw [hydef]; ring
    linarith
  rw [hrN]
  have hrs : 0 ≤ (r - r^2)*(1-u) := mul_nonneg (by nlinarith) (sub_nonneg.mpr hu1)
  rcases le_total x 1 with h | h
  · rw [max_eq_right (by linarith), mul_zero, mul_zero, add_zero]
    linarith [mul_le_mul_of_nonneg_left hux (sq_nonneg r)]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have h4 : (x-1)*(x-1) ≤ x-1 := by nlinarith
    have h5 : y * ((x-1)*(x-1)) ≤ r^2 * (x-1) :=
      mul_le_mul hy h4 (mul_self_nonneg _) (sq_nonneg r)
    linarith [mul_nonneg hr.le (sub_nonneg.mpr hu1)]

theorem two_scalar_up {r x y e H P : ℝ} (hr : 0 < r) (hq : r^2 ≤ 1/2) (hx0 : 0 ≤ x)
    (hy : y ≤ 2) (hex : e ≤ x) (hexy : e ≤ x*y) (hH0 : 0 ≤ H)
    (hP1 : P ≤ 1) (hPx : P ≤ x) (hH : H ≤ max (x - e + (y-1)) 0 * P) :
    (1/r - r + del r 1 * H) * (1/r - r + r*y) ≤ (1/r - r + r*x) * (1/r - r + r*y) - e := by
  have hrr : r * (1/r) = 1 := by field_simp
  have hD := mul_le_mul_of_nonneg_right (del_one_mul hr hy) hH0
  have hrN : r*(1/r - r + r*y) = 1 + r^2*(y-1) := by linear_combination hrr
  suffices h : r^2*H ≤ x*(1 + r^2*(y-1)) - e by
    rw [← hrN] at h
    linarith
  have hr0 := sq_nonneg r
  have h5 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hex)
  rcases le_total 1 y with h | h
  · rw [max_eq_left (by linarith)] at hH
    have h3 : H ≤ (x-e) + (y-1)*x := by
      nlinarith [mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr hex),
        mul_le_mul_of_nonneg_left hPx (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left h3 hr0]
  · have h3 : x*(1-y) ≤ x-e := by linarith
    have h4 : 0 ≤ x*(1-y) := mul_nonneg hx0 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h3 hr0
    have key := hH.trans (mul_le_of_le_one_right (le_max_right _ _) hP1)
    rcases le_total (x - e + (y-1)) 0 with h' | h'
    · rw [max_eq_right h'] at key
      have : H = 0 := le_antisymm key hH0
      rw [this]
      linarith
    · rw [max_eq_left h'] at key
      have h7 := mul_le_mul_of_nonneg_left key hr0
      have h8 := mul_nonneg hr0 (sub_nonneg.mpr h)
      linarith

/-- Two rows with marks of mass exactly one. `h` is the spare capacity. -/
theorem core_two {r α β u v h : ℝ} (hr : 0 < r) (h1 : r^2 ≤ 1/2) (hc : 0 ≤ 1 - 2*r + r^3)
    (hr1 : r ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) (h0 : 0 ≤ h) (hαu : α - u ≤ h) (hβv : β - v ≤ h) :
    r^3*(α*β)*h ≤ r*h - r*(u*β + v*α) + u*v + r^3*(α*β) := by
  have hαβ : α*β ≤ 1 := (mul_le_of_le_one_left hβ hα1).trans hβ1
  have hcoef : 0 ≤ r*(1 - r^2*(α*β)) := by
    have : r^2*(α*β) ≤ 1 := by nlinarith [mul_nonneg hα hβ]
    exact mul_nonneg hr.le (by linarith)
  have uv0 : 0 ≤ u*v := mul_nonneg hu hv
  -- the main case
  have main {α β u v : ℝ} (hα : 0 ≤ α) (hβ1 : β ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (huv : u + v = 1) (h' : 0 ≤ β - v) (hαu : α - u ≤ β - v) :
      0 ≤ r*(β-v)*(1 - r^2*(α*β)) - r*(u*β + v*α) + u*v + r^3*(α*β) := by
    set g := β - v with hg
    have hgu : g ≤ u := by linarith
    have uv0 : 0 ≤ u*v := mul_nonneg hu hv
    have eβ : β = v + g := by rw [hg]; ring
    have r3 : 0 ≤ r^3 := by positivity
    have E0 : 0 ≤ u*v*(1-2*r+r^3) + r^3*(g*(1-u*v-g^2)) := by
      have : 0 ≤ 1-u*v-g^2 := by nlinarith
      positivity
    have E1 : 0 ≤ v*(u*(1-r)+r*g) := by
      have := sub_nonneg.mpr hr1
      positivity
    have e : (u+g) * (r*g*(1 - r^2*(α*β)) - r*(u*β + v*α) + u*v + r^3*(α*β)) =
        α*(u*v*(1-2*r+r^3) + r^3*(g*(1-u*v-g^2))) + (u+g-α)*(v*(u*(1-r)+r*g)) := by
      have ev : v = 1-u := by linarith
      rw [eβ, ev]; ring
    rcases (add_nonneg hu h').eq_or_lt with hz | hz
    · have u0 : u = 0 := by linarith
      have g0 : g = 0 := by linarith
      have a0 : α = 0 := by linarith
      rw [u0, g0, a0]; simp
    · refine nonneg_of_mul_nonneg_right ?_ hz
      rw [e]
      exact add_nonneg (mul_nonneg hα E0) (mul_nonneg (by linarith) E1)
  -- the left side minus the right side decreases in `h`
  have mono {g : ℝ} (hg : g ≤ h)
      (H : 0 ≤ r*g*(1 - r^2*(α*β)) - r*(u*β + v*α) + u*v + r^3*(α*β)) :
      r^3*(α*β)*h ≤ r*h - r*(u*β + v*α) + u*v + r^3*(α*β) := by
    linarith [mul_le_mul_of_nonneg_left hg hcoef]
  rcases le_total (β-v) 0 with b0 | b0 <;> rcases le_total (α-u) 0 with a0 | a0
  · refine mono h0 ?_
    have p1 : 0 ≤ (u-α)*v := mul_nonneg (by linarith) hv
    have p2 : 0 ≤ (v-β)*u := mul_nonneg (by linarith) hu
    have p3 : 0 ≤ (u-α)*(v-β) := mul_nonneg (by linarith) (by linarith)
    have c1 : 0 ≤ r - r^3 := by nlinarith
    have : r*0*(1 - r^2*(α*β)) - r*(u*β + v*α) + u*v + r^3*(α*β) =
      u*v*(1-2*r+r^3) + (r-r^3)*((u-α)*v + (v-β)*u) + r^3*((u-α)*(v-β)) := by ring
    rw [this]; positivity
  · refine mono hαu ?_
    have := main hβ hα1 hv hu (by linarith) a0 (by linarith)
    linarith
  · exact mono hβv (main hα hβ1 hu hv huv b0 (by linarith))
  · rcases le_total (α-u) (β-v) with h2 | h2
    · exact mono hβv (main hα hβ1 hu hv huv b0 h2)
    · refine mono hαu ?_
      have := main hβ hα1 hv hu (by linarith) a0 h2
      linarith

/-- Two rows with marks of any mass at most one, with positive spare capacity. -/
theorem gain_two {r α β u v e : ℝ} (hr : 1/2 ≤ r) (h1 : r ≤ 1139/2000)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (he1 : e ≤ 1+α-u) (he2 : e ≤ 1+β-v) (hj : 0 ≤ α+β-e) :
    (1-r)*((1/r+r*α)*(1/r+r*β) - e) + r^3*(α*β)*(min 1 (α+β-e) + 2*(1-u-v)) +
      r*max (α+β-e-1) 0 ≤ (1/r+r*α-u)*(1/r+r*β-v) - e := by
  have h0 : 0 < r := by linarith
  obtain ⟨q0, q1, -⟩ := upper_sq hr h1
  have hrr : r*(1/r) = 1 := by field_simp
  have hinv : r + 1 ≤ 1/r := by rw [le_div_iff₀ h0]; nlinarith
  have hαβ : α*β ≤ 1 := (mul_le_of_le_one_left hβ hα1).trans hβ1
  have hαβ0 : 0 ≤ α*β := mul_nonneg hα hβ
  have hw : 0 ≤ 1-u-v := by linarith
  set w := 1-u-v with hwdef
  have r3 : 2*r^3 ≤ r := by nlinarith
  have r30 : 0 ≤ r^3 := by positivity
  -- the difference of the two sides without the corrections
  have ident : (1/r+r*α-u)*(1/r+r*β-v) - e - (1-r)*((1/r+r*α)*(1/r+r*β) - e) =
      w*(1/r) + r*(α+β-e) - r*(u*β+v*α) + u*v + r^3*(α*β) := by
    rw [hwdef]
    linear_combination (1/r + r*α + r*β - 0) * hrr
  suffices H : r^3*(α*β)*(min 1 (α+β-e) + 2*w) + r*max (α+β-e-1) 0 ≤
      w*(1/r) + r*(α+β-e) - r*(u*β+v*α) + u*v + r^3*(α*β) by linarith
  have wgain : r^3*(α*β)*(2*w) ≤ r*β*w := by
    have : 2*r^3*(α*β) ≤ r*β := by
      calc 2*r^3*(α*β) ≤ r*(α*β) := mul_le_mul_of_nonneg_right r3 hαβ0
        _ ≤ r*(1*β) := by gcongr
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_right this hw]
  have hw1 := mul_le_mul_of_nonneg_left hinv hw
  rcases le_total 1 (α+β-e) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    have c1 : u*β ≤ u := mul_le_of_le_one_right hu hβ1
    have c2 : v*α ≤ v := mul_le_of_le_one_right hv hα1
    have c3 : r*(u*β+v*α) ≤ r*(1-w) := mul_le_mul_of_nonneg_left (by linarith) h0.le
    have c4 : r*β*w ≤ 1*w := mul_le_mul_of_nonneg_right (by nlinarith) hw
    have := mul_nonneg hu hv
    have := mul_nonneg h0.le hw
    linarith
  · rw [min_eq_right h, max_eq_right (by linarith), mul_zero, add_zero]
    have hc : 0 ≤ 1 - 2*r + r^3 := by nlinarith
    -- fill up the marks in the first row
    have key : r^3*(α*β)*(α+β-e) ≤ r*(α+β-e+w) - r*((u+w)*β+v*α) + (u+w)*v + r^3*(α*β) := by
      rcases le_total (α+β-e+w) 1 with h' | h'
      · have := core_two (h := α+β-e+w) h0 (by linarith) hc (by linarith) hα hβ hα1 hβ1
          (add_nonneg hu hw) hv (by rw [hwdef]; ring) (by linarith) (by linarith) (by linarith)
        have := mul_nonneg (mul_nonneg r30 hαβ0) hw
        linarith
      · have c1 : (u+w)*β ≤ u+w := mul_le_of_le_one_right (add_nonneg hu hw) hβ1
        have c2 : v*α ≤ v := mul_le_of_le_one_right hv hα1
        have c3 : r*((u+w)*β+v*α) ≤ r*1 := mul_le_mul_of_nonneg_left (by linarith) h0.le
        have c4 := mul_nonneg (add_nonneg hu hw) hv
        have c5 := mul_le_mul_of_nonneg_left h (mul_nonneg r30 hαβ0)
        have c6 := mul_le_mul_of_nonneg_left h' h0.le
        linarith
    have c7 : w*v ≤ w := mul_le_of_le_one_right hw (by linarith)
    linarith

end Neutral
