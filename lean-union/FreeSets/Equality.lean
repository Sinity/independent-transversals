module

public import FreeSets.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound is attained by equal classes only

`System.Classes` says that every label of positive weight is in conflict with mass `1 / n` in each
other row, and that conflict is transitive between different rows. So there are `n` classes, each
with the mass `1 / n` in every row.
-/

@[expose] public section

open Finset

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] {S : System I L} [Fintype I]

local notation "n" => (Fintype.card I : ℝ)

/-! ### The bound -/

/-- A weak form of the bound for the sum of the terms `spread`. -/
lemma spread_cut (hn : 1 < Fintype.card I) (ht : 1 / 2 < S.int S.deg / n) :
    (S.int S.deg / n - 1 / 2) ^ 2 * S.int S.spread ≤
      2 * (S.int S.deg / n - 1 / 2) ^ 2 * S.int (fun a ↦ S.deg a * S.spread a) +
        (n - 2) / (n - 1) / 27 * S.variance := by
  set d := S.int S.deg / n with hd
  have n1 : 0 < n - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have n2 : 0 ≤ (n - 2) / (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) n1.le
  rw [variance, ← hd, ← int_mul, ← int_mul, ← int_mul, ← int_add]
  refine int_mono fun a ↦ ?_
  have hD := S.deg_nonneg a
  have hs := S.spread_nonneg hn a
  rcases le_or_gt (1 / 2) (S.deg a) with h | h
  · have h1 := mul_nonneg (mul_nonneg (sq_nonneg (d - 1 / 2)) hs) (sub_nonneg.mpr h)
    have h2 := mul_nonneg n2 (sq_nonneg (S.deg a - d))
    linarith
  · have h1 : S.spread a ≤ (n - 2) / (n - 1) * S.deg a ^ 2 := by
      have h2 : S.squares a ≤ S.deg a ^ 2 := by
        rw [← sq_squares, sq, deg, ← int_mul_right]
        refine int_mono fun c ↦ mul_le_mul_of_nonneg_left ?_ (S.con_nonneg a c)
        refine int_mono fun x ↦ ?_
        rcases S.same_eq c x with h | h <;> simp [h, S.con_nonneg]
      have h3 : (n - 2) / (n - 1) * S.deg a ^ 2 = S.deg a ^ 2 - S.deg a ^ 2 / (n - 1) := by
        field_simp
        ring
      rw [h3, spread]
      linarith
    have h3 : S.deg a ^ 2 * (1 - 2 * S.deg a) ≤ 1 / 27 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ S.deg a + 1 / 6) (sq_nonneg (S.deg a - 1 / 3))]
    have h4 : (d - 1 / 2) ^ 2 ≤ (S.deg a - d) ^ 2 := by nlinarith
    have h5 : S.spread a * (1 - 2 * S.deg a) ≤ (n - 2) / (n - 1) / 27 := by
      have h6 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - 2 * S.deg a)
      have h7 := mul_le_mul_of_nonneg_left h3 n2
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (d - 1 / 2))
    have h7 := mul_le_mul_of_nonneg_left h4 (div_nonneg n2 (by norm_num : (0 : ℝ) ≤ 27))
    linarith

/-- The union condition for all conflicts together, in terms of the variance. -/
lemma int_deg_mul (hn : 1 < Fintype.card I) : S.int S.deg * (n - 1 - S.int S.deg) =
    n * S.variance + (n - 1) * (S.gaps + S.lones + S.int S.spread) := by
  have n1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 := S.int_deg_eq
  have h2 : S.int S.squares =
      1 / (n - 1) * S.int (fun a ↦ S.deg a ^ 2) + S.int S.spread := by
    rw [← int_mul, ← int_add]
    refine int_congr fun a ↦ ?_
    unfold spread
    ring
  have h3 := S.variance_eq (by omega)
  have h4 : S.int (fun a ↦ S.deg a ^ 2) = S.variance + S.int S.deg ^ 2 / n := by linarith
  rw [h2, h4] at h1
  have h5 : 1 / (n - 1) * (n - 1) = 1 := div_mul_cancel₀ _ (by linarith)
  have h6 : S.int S.deg ^ 2 / n * n = S.int S.deg ^ 2 := div_mul_cancel₀ _ (by linarith)
  linear_combination (n - 1) * h1 + (S.variance + S.int S.deg ^ 2 / n) * h5 + h6

lemma int_deg_le (hS : S.Union) (hn : 1 < Fintype.card I) : S.int S.deg ≤ n - 1 := by
  have n1 : (1 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ S.int S.deg := int_nonneg S.deg_nonneg
  have h1 := mul_nonneg (by linarith : 0 ≤ n) S.variance_nonneg
  have hJ : 0 ≤ S.int S.spread := int_nonneg (S.spread_nonneg hn)
  have h2 := mul_nonneg (by linarith : 0 ≤ n - 1)
    (add_nonneg (add_nonneg (S.gaps_nonneg hS) S.lones_nonneg) hJ)
  have := S.int_deg_mul hn
  by_contra h
  nlinarith

/-- **The bound**, and what equality says about the variance and the slack terms. -/
theorem target_le (hS : S.Union) (hn : 5 ≤ Fintype.card I) :
    target n ≤ S.sum4 Pattern.free4 ∧ (S.sum4 Pattern.free4 = target n →
      S.int S.deg = n - 1 ∧ S.variance = 0 ∧ S.gaps = 0 ∧ S.lones = 0) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < n := by linarith
  have n1 : 0 < n - 1 := by linarith
  have hm := S.main_le hS hn
  have hV := S.variance_nonneg
  have hU := S.gaps_nonneg hS
  have hP := S.lones_nonneg
  have ht : 0 ≤ S.int S.deg := int_nonneg S.deg_nonneg
  have hF : 0 ≤ S.int fun a ↦ S.deg a * S.spread a :=
    int_nonneg fun a ↦ mul_nonneg (S.deg_nonneg a) (S.spread_nonneg (by omega) a)
  have hJ : 0 ≤ S.int S.spread := int_nonneg (S.spread_nonneg (by omega))
  have rel := S.int_deg_mul (by omega)
  have ht1 := S.int_deg_le hS (by omega)
  have hf := factor_pos hn' ht1
  have hfV := mul_nonneg hf.le hV
  have hU' : 0 ≤ (8 * n - 24) * S.gaps := mul_nonneg (by linarith) hU
  have hP' : 0 ≤ (9 * n - 33) * S.lones := mul_nonneg (by linarith) hP
  have fin (h : S.int S.deg = n - 1) : target n ≤ S.sum4 Pattern.free4 ∧
      (S.sum4 Pattern.free4 = target n →
        S.int S.deg = n - 1 ∧ S.variance = 0 ∧ S.gaps = 0 ∧ S.lones = 0) := by
    have h1 : main n (S.int S.deg) = target n := by rw [h, main_eq hn']
    refine ⟨by linarith, fun h2 ↦ ⟨h, ?_, ?_, ?_⟩⟩
    · exact (mul_eq_zero.mp (by linarith : factor n (S.int S.deg) * S.variance = 0)).resolve_left
        hf.ne'
    · exact (mul_eq_zero.mp (by linarith : (8 * n - 24) * S.gaps = 0)).resolve_left (by linarith)
    · exact (mul_eq_zero.mp (by linarith : (9 * n - 33) * S.lones = 0)).resolve_left (by linarith)
  rcases ht1.eq_or_lt with h | h
  · exact fin h
  rcases hn.eq_or_lt with h5 | h6
  · have e5 : n = 5 := by exact_mod_cast h5.symm
    rw [e5] at hm rel fin ht1 ⊢
    have cut := S.spread_cut (by omega)
    rw [e5] at cut
    have := five (F := S.int fun a ↦ S.deg a * S.spread a) ht (by linarith) hV hF hU hP
      (J := S.int S.spread) (by linarith) fun h ↦ by linarith [cut (by linarith)]
    refine ⟨by linarith [this.1], fun h ↦ (fin ?_).2 h⟩
    linarith [this.2 (by linarith [this.1])]
  · have h7 : 6 ≤ Fintype.card I := h6
    have := target_lt_main (by exact_mod_cast h7) h
    exact ⟨by linarith, fun h ↦ by linarith⟩

/-! ### Equal classes -/

/-- There are `n` classes, each of mass `1 / n` in every row. -/
structure Classes (S : System I L) : Prop where
  part_eq : ∀ a b, 0 < S.w a → 0 < S.w b → S.same a b = 0 → S.part a b = 1 / n
  trans : ∀ a b c, 0 < S.w a → 0 < S.w b → 0 < S.w c → S.con a b = 1 → S.con a c = 1 →
    S.same b c = 0 → S.con b c = 1

omit [Fintype I] in
lemma int_congr_pos {f g : L → ℝ} (h : ∀ x, 0 < S.w x → f x = g x) : S.int f = S.int g := by
  refine sum_congr rfl fun x _ ↦ ?_
  rcases (S.nonneg x).eq_or_lt with h1 | h1
  · simp [← h1]
  · rw [h x h1]

omit [Fintype I] in
lemma eq_zero_of_int {f : L → ℝ} (h0 : ∀ x, 0 < S.w x → 0 ≤ f x) (h : S.int f = 0) {x : L}
    (hx : 0 < S.w x) : f x = 0 := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    rcases (S.nonneg y).eq_or_lt with h1 | h1
    · simp [← h1]
    · exact mul_nonneg h1.le (h0 y h1)).mp h x (mem_univ x)
  exact (mul_eq_zero.mp h1).resolve_left hx.ne'

omit [Fintype I] in
lemma eq_zero_of_edges {F : L → L → ℝ} (h0 : ∀ a b, S.con a b = 1 → 0 ≤ F a b)
    (h : S.edges F = 0) {a b : L} (ha : 0 < S.w a) (hb : 0 < S.w b) (hab : S.con a b = 1) :
    F a b = 0 := by
  have h1 (a b : L) : 0 ≤ S.con a b * F a b := by
    rcases S.con_eq a b with h | h
    · simp [h]
    · simpa [h] using h0 a b h
  have h2 := eq_zero_of_int (fun a _ ↦ int_nonneg (h1 a)) h ha
  simpa [hab] using eq_zero_of_int (fun b _ ↦ h1 a b) h2 hb

theorem Classes.of_eq (hS : S.Union) (hn : 0 < Fintype.card I)
    (h : S.int S.deg = n - 1 ∧ S.variance = 0 ∧ S.gaps = 0 ∧ S.lones = 0) : S.Classes := by
  obtain ⟨ht, hV, hU, hP⟩ := h
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  have hd {a : L} (ha : 0 < S.w a) : S.deg a = (n - 1) / n := by
    have := eq_zero_of_int (fun a _ ↦ sq_nonneg _) hV ha
    rw [ht] at this
    linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
  have hl {a b : L} (ha : 0 < S.w a) (hb : 0 < S.w b) (hab : S.con a b = 1) : S.lone a b = 0 :=
    eq_zero_of_edges (fun a b _ ↦ S.lone_nonneg a b) hP ha hb hab
  have hp {a b : L} (ha : 0 < S.w a) (hb : 0 < S.w b) (hab : S.con a b = 1) :
      S.part a b = 1 / n := by
    have hba : S.con b a = 1 := by rw [con_comm, hab]
    have h1 := S.deg_add b a
    rw [hl hb ha hba, eq_zero_of_edges hS hU hb ha hba, hd hb] at h1
    have h2 : (n - 1) / n = 1 - 1 / n := by field_simp
    linarith
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b c ha hb hc hab hac hbc ↦ ?_⟩
  · have h1 (c : L) (_ : 0 < S.w c) : 0 ≤ 1 / n * (1 - S.same a c) - S.part a c := by
      rcases S.same_eq a c with h | h
      · by_cases h2 : ∃ x, 0 < S.w x ∧ S.con a x * S.same c x = 1
        · obtain ⟨x, hx, h2⟩ := h2
          have h3 : S.same c x = 1 := by
            rcases S.same_eq c x with h3 | h3
            · simp [h3] at h2
            · exact h3
          rw [h3, mul_one] at h2
          rw [show S.part a c = S.part a x from avg_congr h3 _, hp ha hx h2, h]
          simp
        · push Not at h2
          have h3 : S.part a c = S.int fun _ ↦ 0 := int_congr_pos fun x hx ↦ by
            have := h2 x hx
            rcases S.con_eq a x with h4 | h4 <;> rcases S.same_eq c x with h5 | h5 <;> simp_all
          rw [h3, int_const, h]
          simp
      · have : S.part a c = 0 := by
          rw [part, ← avg_congr h, avg_eq_zero (S.con_mul_same a)]
        rw [this, h]
        simp
    have h2 : S.int (fun c ↦ 1 / n * (1 - S.same a c) - S.part a c) = 0 := by
      rw [int_sub, int_mul, int_sub, int_const, int_same]
      change _ - S.int (S.avg _) = 0
      rw [int_avg]
      change _ - S.deg a = 0
      rw [hd ha]
      field_simp
      ring
    have h3 := eq_zero_of_int h1 h2 hb
    rw [hab] at h3
    linarith
  · have hba : S.con b a = 1 := by rw [con_comm, hab]
    have h1 := eq_zero_of_int (fun c _ ↦ S.lone_term_nonneg b a c) (hl hb ha hba) hc
    rw [hac, hbc] at h1
    linarith

/-- `1` for two labels in different rows without conflict. -/
noncomputable def apart (S : System I L) (a b : L) : ℝ := 1 - S.same a b - S.con a b

omit [Fintype I] in
lemma apart_eq (a b : L) : S.apart a b = 0 ∨ (S.same a b = 0 ∧ S.con a b = 0) := by
  have h1 := S.con_mul_same a b
  rcases S.same_eq a b with h2 | h2 <;> rcases S.con_eq a b with h3 | h3 <;> simp_all [apart]

omit [Fintype I] in
lemma same_mul_same {a b : L} (h1 : S.same a b = 0) (c : L) : S.same a c * S.same b c = 0 := by
  rcases S.same_eq a c with h2 | h2 <;> rcases S.same_eq b c with h3 | h3 <;> simp [h2, h3]
  have : S.same a b = 1 := by simp [same, s, row_eq h2, row_eq h3]
  linarith

namespace Classes

variable (h : S.Classes) {a b c : L} (ha : 0 < S.w a) (hb : 0 < S.w b) (hc : 0 < S.w c)
  (hn : 0 < Fintype.card I)

include h

lemma con_mul_con (ha : 0 < S.w a) (hb : 0 < S.w b) (hc : 0 < S.w c) (h1 : S.same a b = 0)
    (h2 : S.con a b = 0) : S.con a c * S.con b c = 0 := by
  rcases S.con_eq a c with h3 | h3 <;> rcases S.con_eq b c with h4 | h4 <;> simp [h3, h4]
  have := h.trans c a b hc ha hb (by rw [con_comm, h3]) (by rw [con_comm, h4]) h1
  linarith

lemma int_part (ha : 0 < S.w a) (hb : 0 < S.w b) (h1 : S.same a b = 0) :
    S.int (fun d ↦ S.con a d * S.same b d) = 1 / n := h.part_eq a b ha hb h1

include ha hn

lemma deg_eq : S.deg a = (n - 1) / n := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : S.deg a = S.int fun c ↦ 1 / n * (1 - S.same a c) := by
    rw [deg, ← int_avg]
    refine int_congr_pos fun c hc ↦ ?_
    rcases S.same_eq a c with h2 | h2
    · rw [h2, sub_zero, mul_one]
      exact h.part_eq a c ha hc h2
    · rw [← avg_congr h2, avg_eq_zero (S.con_mul_same a), h2]
      simp
  rw [h1, int_mul, int_sub, int_const, int_same]
  ring

lemma int_one : S.int (S.apart a) = (n - 1) ^ 2 / n := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  unfold apart
  simp only [int_sub, int_const, int_same]
  change _ - S.deg a = _
  rw [h.deg_eq ha hn]
  field_simp

include hb

lemma int_two : S.int (fun c ↦ S.apart a b * (S.apart a c * S.apart b c)) =
    (n - 2) ^ 2 / n * S.apart a b := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  rw [int_mul]
  rcases apart_eq (S := S) a b with h1 | ⟨h1, h2⟩
  · simp [h1]
  have e (c : L) (hc : 0 < S.w c) : S.apart a c * S.apart b c = 1 - S.same a c - S.same b c -
      S.con a c - S.con b c + S.con a c * S.same b c + S.con b c * S.same a c := by
    unfold apart
    linear_combination same_mul_same h1 c + h.con_mul_con ha hb hc h1 h2
  rw [mul_comm]
  congr 1
  rw [int_congr_pos e]
  simp only [int_add, int_sub, int_const, int_same, h.int_part ha hb h1,
    h.int_part hb ha ((same_comm b a).trans h1)]
  change _ - S.deg a - S.deg b + _ + _ = _
  rw [h.deg_eq ha hn, h.deg_eq hb hn]
  field_simp
  ring

include hc

lemma int_three : S.int (fun d ↦ S.apart a b * (S.apart a c * S.apart b c) *
    (S.apart a d * (S.apart b d * S.apart c d))) =
      (n - 3) ^ 2 / n * (S.apart a b * (S.apart a c * S.apart b c)) := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  rw [int_mul]
  rcases apart_eq (S := S) a b with h1 | ⟨h1, h2⟩
  · simp [h1]
  rcases apart_eq (S := S) a c with h3 | ⟨h3, h4⟩
  · simp [h3]
  rcases apart_eq (S := S) b c with h5 | ⟨h5, h6⟩
  · simp [h5]
  have e (d : L) (hd : 0 < S.w d) : S.apart a d * (S.apart b d * S.apart c d) =
      1 - S.same a d - S.same b d - S.same c d - S.con a d - S.con b d - S.con c d +
      S.con a d * S.same b d + S.con b d * S.same a d + S.con a d * S.same c d +
      S.con c d * S.same a d + S.con b d * S.same c d + S.con c d * S.same b d := by
    unfold apart
    linear_combination (1 - S.same c d - S.con c d) *
        (same_mul_same h1 d + h.con_mul_con ha hb hd h1 h2) +
      (1 - S.con b d) * same_mul_same h3 d + (1 - S.same b d) * h.con_mul_con ha hc hd h3 h4 +
      (1 - S.con a d) * same_mul_same h5 d + (1 - S.same a d) * h.con_mul_con hb hc hd h5 h6
  rw [mul_comm]
  congr 1
  rw [int_congr_pos e]
  simp only [int_add, int_sub, int_const, int_same, h.int_part ha hb h1,
    h.int_part hb ha ((same_comm b a).trans h1), h.int_part ha hc h3,
    h.int_part hc ha ((same_comm c a).trans h3), h.int_part hb hc h5,
    h.int_part hc hb ((same_comm c b).trans h5)]
  change _ - S.deg a - S.deg b - S.deg c + _ + _ + _ + _ + _ + _ = _
  rw [h.deg_eq ha hn, h.deg_eq hb hn, h.deg_eq hc hn]
  field_simp
  ring

omit ha hb hc

/-- The number of choices of three labels for equal classes. -/
theorem sum_three : S.int (fun a ↦ S.int fun b ↦ S.int fun c ↦
    S.apart a b * (S.apart a c * S.apart b c)) = (n - 1) ^ 2 * ((n - 2) ^ 2 / n) := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (a : L) (ha : 0 < S.w a) : S.int (fun b ↦ S.int fun c ↦
      S.apart a b * (S.apart a c * S.apart b c)) = (n - 2) ^ 2 / n * ((n - 1) ^ 2 / n) := by
    rw [int_congr_pos fun b hb ↦ h.int_two ha hb hn, int_mul]
    exact congrArg _ (h.int_one ha hn)
  rw [int_congr_pos h1, int_const]
  field_simp

/-- The number of choices of four labels for equal classes. -/
theorem sum4_eq : S.sum4 Pattern.free4 = target n := by
  have n0 : n ≠ 0 := by exact_mod_cast hn.ne'
  have e (a b c d : L) : (Pattern.free4 (S.pattern a b c d) : ℝ) =
      S.apart a b * (S.apart a c * S.apart b c) *
        (S.apart a d * (S.apart b d * S.apart c d)) := by
    simp only [Pattern.free4, pattern, apart, same, con]
    push_cast
    ring
  rw [System.sum4_eq]
  simp only [e]
  rw [int_congr_pos fun a ha ↦ int_congr_pos fun b hb ↦
    (int_congr_pos fun c hc ↦ h.int_three ha hb hc hn).trans (int_mul _)]
  rw [int_congr fun a ↦ int_mul _, int_mul, h.sum_three hn, target]
  field_simp

end Classes

end FreeSets.System
