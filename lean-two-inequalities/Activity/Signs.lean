import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace NTSign

noncomputable def x (r : ℝ) := r / (1 + 2*r)
noncomputable def bracket (r : ℝ) (j : ℕ) := r^j - (1+r)*(-1)^j
noncomputable def bin (q : ℕ) (r : ℝ) (j : ℕ) := (q.choose j : ℝ) * (x r / q)^j
noncomputable def fac (r : ℝ) (j : ℕ) := x r ^ j / (j.factorial : ℝ)

theorem x_pos {r : ℝ} (hr : 0 < r) : 0 < x r := by
  unfold x
  positivity

theorem x_lt {r : ℝ} (hr : 0 < r) : x r < r := by
  exact div_lt_self hr (by linarith)

private lemma parity (k : ℕ) : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> simp [h]

/-- At each even endpoint reserve x times its mass for the following odd term.
Only the prefix up to n is used. -/
theorem paired {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (b : ℕ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) (hb : ∀ j, 2 ≤ j → j ≤ n → 0 ≤ b j)
    (hs : ∀ j, 2 ≤ j → j < n → (-1:ℝ)^j = 1 → 3 * b (j+1) ≤ x r * b j) :
    ∑ j ∈ Icc 2 n, b j * bracket r j ≤ (x r - r) * b 2 := by
  have hx := x_pos hr
  have hxr := x_lt hr
  have evenTerm (j : ℕ) (hj : 2 ≤ j) (he : (-1:ℝ)^j = 1) :
      bracket r j ≤ -r := by
    unfold bracket
    rw [he]
    linarith [pow_le_one₀ hr.le hu (n := j)]
  suffices H : ∀ k, 2 ≤ k → k ≤ n →
      (∑ j ∈ Icc 2 k, b j * bracket r j) +
      (if (-1:ℝ)^k = 1 then x r * b k else 0) ≤ (x r - r) * b 2 by
    have h := H n hn le_rfl
    split at h
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg hx.le (hb n hn le_rfl))) h
    · simpa using h
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h2
    have h := mul_le_mul_of_nonneg_left (evenTerm 2 le_rfl (by norm_num)) (hb 2 le_rfl h2)
    rw [Icc_self, sum_singleton, ite_eq_left (by norm_num)]
    linarith
  | succ k hk ih =>
    intro hkn
    specialize ih (by omega)
    rw [sum_Icc_succ_top (Nat.le_succ_of_le hk), pow_succ]
    have hn' := hb (k+1) (by omega) hkn
    rcases parity k with h | h
    · rw [ite_eq_left h] at ih
      rw [h, ite_eq_right (by norm_num)]
      have ho : bracket r (k+1) ≤ 3 := by
        unfold bracket
        rw [pow_succ (-1:ℝ), h]
        linarith [pow_le_one₀ hr.le hu (n := k+1)]
      linarith [mul_le_mul_of_nonneg_left ho hn', hs k hk hkn h]
    · rw [ite_eq_right (by rw [h]; norm_num)] at ih
      rw [h, ite_eq_left (by norm_num)]
      have he := evenTerm (k+1) (by omega) (by rw [pow_succ, h]; norm_num)
      linarith [mul_le_mul_of_nonneg_left he hn', mul_le_mul_of_nonneg_right hxr.le hn']

/-- No division by a coefficient is needed. -/
structure Factors (r : ℝ) (n : ℕ) (b : ℕ → ℝ) : Prop where
  pos : ∀ j, 2 ≤ j → j ≤ n → 0 < b j
  step : ∀ j, 2 ≤ j → j < n → 3 * b (j+1) ≤ x r * b j

theorem bin_factors {r : ℝ} (hr : 0 < r) {q n : ℕ} (hn : n ≤ q) :
    Factors r n (bin q r) := by
  have hx := x_pos hr
  have hp (j : ℕ) (hj : 2 ≤ j) (hjq : j ≤ n) : 0 < bin q r j := by
    have hq : 0 < q := by omega
    have hc := Nat.choose_pos (hjq.trans hn)
    unfold bin
    positivity
  refine ⟨hp, ?_⟩
  intro j hj hjn
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc : (q.choose (j+1) : ℝ) * ((j:ℝ)+1) =
      (q.choose j : ℝ) * ((q-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq q j
  have hsub : ((q-j : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q j
  calc
    _ ≤ ((j:ℝ)+1) * bin q r (j+1) := by
      apply mul_le_mul_of_nonneg_right _ (hp _ (by omega) hjn).le
      exact_mod_cast (show 3 ≤ j + 1 by omega)
    _ = ((q-j : ℕ) : ℝ) * ((x r / q) * bin q r j) := by
      unfold bin
      rw [pow_succ, ← mul_assoc, mul_comm ((j:ℝ)+1), hc]
      ring
    _ ≤ (q:ℝ) * ((x r / q) * bin q r j) :=
      mul_le_mul_of_nonneg_right hsub (mul_nonneg (div_nonneg hx.le hq.le) (hp j hj hjn.le).le)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hq.ne']

theorem fac_factors {r : ℝ} (hr : 0 < r) (n : ℕ) : Factors r n (fac r) := by
  have hx := x_pos hr
  have hp (j : ℕ) : 0 < fac r j := by
    have hf := Nat.factorial_pos j
    unfold fac
    positivity
  refine ⟨fun j _ _ => hp j, ?_⟩
  intro j hj _
  calc
    _ ≤ ((j:ℝ)+1) * fac r (j+1) := by
      apply mul_le_mul_of_nonneg_right _ (hp _).le
      exact_mod_cast (show 3 ≤ j + 1 by omega)
    _ = _ := by
      unfold fac
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
        mul_comm ((j:ℝ)+1) (j.factorial : ℝ), ← div_div, mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
      ring

/-- Only the weights within each pair must be ordered. -/
theorem weighted {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {b : ℕ → ℝ} (hf : Factors r n b) (D : ℕ → ℝ)
    (hd : ∀ j, 2 ≤ j → j ≤ n → 0 ≤ D j)
    (hm : ∀ j, 2 ≤ j → j < n → (-1:ℝ)^j = 1 → D (j+1) ≤ D j) :
    ∑ j ∈ Icc 2 n, b j * bracket r j * D j ≤ (x r - r) * (b 2 * D 2) := by
  have h := paired hr hu (fun j => b j * D j) hn
    (fun j hj hjn => mul_nonneg (hf.pos j hj hjn).le (hd j hj hjn))
  simp only [mul_right_comm (b _) (D _) (bracket r _)] at h
  apply h
  intro j hj hjn he
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul (hf.step j hj hjn) (hm j hj hjn he)
    (hd _ (by omega) hjn) (mul_nonneg (x_pos hr).le (hf.pos j hj hjn.le).le)

theorem strict {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {b : ℕ → ℝ} (hf : Factors r n b) :
    ∑ j ∈ Icc 2 n, b j * bracket r j < 0 := by
  apply lt_of_le_of_lt (paired hr hu b hn (fun j hj hjn => (hf.pos j hj hjn).le)
    (fun j hj hjn _ => hf.step j hj hjn))
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (x_lt hr)) (hf.pos 2 le_rfl hn)

theorem bin_sign {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {q k : ℕ} (hk : 2 ≤ k) (hq : k ≤ q) :
    ∑ j ∈ Icc 2 k, (q.choose j : ℝ) * ((r / (1 + 2*r)) / q)^j *
      (r^j - (1+r)*(-1)^j) < 0 :=
  strict hr hu hk (bin_factors hr hq)

theorem fac_sign {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, (r / (1 + 2*r))^j / (j.factorial : ℝ) *
      (r^j - (1+r)*(-1)^j) < 0 :=
  strict hr hu hk (fac_factors hr k)

/-- For decreasing weights the last weight alone needs a sign.
The sum vanishes exactly when the quadratic weight does. -/
theorem decreasing {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {b : ℕ → ℝ} (hf : Factors r n b) (D : ℕ → ℝ)
    (hd : 0 ≤ D n) (hm : ∀ j, 2 ≤ j → j < n → D (j+1) ≤ D j) :
    (∑ j ∈ Icc 2 n, b j * bracket r j * D j ≤ 0) ∧
    ((∑ j ∈ Icc 2 n, b j * bracket r j * D j) = 0 ↔ D 2 = 0) := by
  have anti (i j : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : D j ≤ D i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hm k (hi.trans hk) hj).trans (ih (by omega))
  have hp (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) := hd.trans (anti j n hj hjn le_rfl)
  have hw := weighted hr hu hn hf D hp (fun j hj hjn _ => hm j hj hjn)
  have h2 := hf.pos 2 le_rfl hn
  have hx := sub_neg.mpr (x_lt hr)
  refine ⟨hw.trans (mul_nonpos_of_nonpos_of_nonneg hx.le
    (mul_nonneg h2.le (hp 2 le_rfl hn))), ?_⟩
  constructor
  · intro he
    by_contra hne
    exact (hw.trans_lt (mul_neg_of_neg_of_pos hx
      (mul_pos h2 (lt_of_le_of_ne (hp 2 le_rfl hn) (Ne.symm hne))))).ne he
  · intro he
    apply sum_eq_zero
    intro j hj
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hj
    rw [le_antisymm ((anti 2 j le_rfl hl hu').trans_eq he) (hp j hl hu'), mul_zero]

theorem boundary :
    (∑ j ∈ Icc 2 2, bin 2 1 j * bracket 1 j) = -1/36 ∧
    (∑ j ∈ Icc 2 3, bin 3 1 j * bracket 1 j) = -8/243 ∧
    (∑ j ∈ Icc 2 3, fac 1 j * bracket 1 j) = -1/27 := by
  rw [show 3 = (2:ℕ)+1 by rfl, sum_Icc_succ_top (by decide : 2 ≤ 2+1),
    sum_Icc_succ_top (by decide : 2 ≤ 2+1)]
  norm_num [bin, fac, x, bracket, Nat.choose, Nat.factorial]

end NTSign
