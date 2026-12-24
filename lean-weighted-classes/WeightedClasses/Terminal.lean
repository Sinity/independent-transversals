module

public import WeightedClasses.Columns

/-!
# The case without open pairs

Columns have sum at most `1`, and at most `3 / 4` if they have three or more entries. A column is
open if its sum is below its bound. If no row has two entries in open columns and no column with two
entries is full, the loss is at most `(k - 1) * log 2` for `k` rows.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The number of entries of a column. -/
def arity (p : ι → J → ℝ) (j : J) : ℕ := #{i | p i j ≠ 0}

/-- The largest sum allowed in a column. -/
def cap (p : ι → J → ℝ) (j : J) : ℝ := if arity p j ≤ 2 then 1 else 3 / 4

structure Valid (p : ι → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  row : ∀ i, ∑ j, p i j = 1
  col : ∀ j, ∑ i, p i j ≤ cap p j

omit [Fintype J] in
theorem cap_le_one (p : ι → J → ℝ) (j : J) : cap p j ≤ 1 := by
  unfold cap; split_ifs <;> norm_num

/-- Three or four rows and as many columns with two entries as possible: `d` is what these columns
lack to be full. -/
theorem critical {m : ℕ} {H P d g c : ℝ} (hc : 51 / 200 ≤ c) (hH : H = m * (3 / 4))
    (hP : P = 2 + d - H) (d0 : 0 ≤ d) (hg : d / 2 ≤ g ∨ 1 / 2 ≤ d) (P0 : 0 ≤ P) (g0 : 0 ≤ g) :
    log 2 ≤ H * c + P * log 2 + g := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  norm_num at l1 l2
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have h1 := mul_le_mul_of_nonneg_left hc H0
  have h2 := mul_le_mul_of_nonneg_left l1.le P0
  by_cases m2 : m ≤ 2
  · have : (m : ℝ) ≤ 2 := by exact_mod_cast m2
    linarith
  by_cases m4 : 4 ≤ m
  · have : (4 : ℝ) ≤ m := by exact_mod_cast m4
    linarith
  obtain rfl : m = 3 := by omega
  norm_num at hH
  rcases hg with h | h <;> linarith

/-- The numbers: `H`, `P`, `s` are the masses in large columns, in columns with one entry and in the
`b` columns with two entries, and `g` is the gain of the latter. -/
theorem numbers {k b m : ℕ} {H P s g : ℝ} (k0 : 0 < k) (hb : 2 * b ≤ k) (hk : H + P + s = k)
    (H0 : 0 ≤ H) (P0 : 0 ≤ P) (sb : s ≤ b) (g0 : 0 ≤ g) (small : k ≤ 2 → H = 0)
    (full : k < 2 * b + 3 → H = m * (3 / 4)) (none : k = 2 * b → P = 0) (sb' : 0 < b → s < b)
    (hg : (b - s) / 2 ≤ g ∨ s ≤ b - 1 / 2) : log 2 ≤ H * rate k + P * log 2 + g := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  norm_num at l1 l2
  have hbR : 2 * (b : ℝ) ≤ k := by exact_mod_cast hb
  -- enough mass outside the columns with two entries
  have crude : ∀ c : ℝ, 0 ≤ c → c ≤ rate k → c ≤ 0.69 → 0.6931471808 ≤ (H + P) * c →
      log 2 ≤ H * rate k + P * log 2 + g := by
    intro c c0 h1 h2 h3
    have := mul_le_mul_of_nonneg_left h1 H0
    have := mul_le_mul_of_nonneg_left (show c ≤ log 2 by norm_num at h2; linarith) P0
    norm_num at h3
    linarith
  by_cases h9 : 9 ≤ k
  · have h5 : (5 : ℝ) ≤ k - b := by
      have : 5 + b ≤ k := by omega
      have : (5 : ℝ) + b ≤ k := by exact_mod_cast this
      linarith
    exact crude 0.155 (by norm_num) (rate_all k0) (by norm_num) (by norm_num; linarith)
  have hk8 : k ≤ 8 := by omega
  interval_cases k
  · obtain rfl : b = 0 := by omega
    have := small (by norm_num)
    norm_num at hk sb hbR
    have hP : 1 ≤ P := by linarith
    have := mul_le_mul_of_nonneg_right hP (by linarith : 0 ≤ log 2)
    rw [‹H = 0›]
    linarith
  · have hH := small (by norm_num)
    have b1 : (b : ℝ) ≤ 1 := by exact_mod_cast (by omega : b ≤ 1)
    norm_num at hk
    have hP : 1 ≤ P := by linarith
    have := mul_le_mul_of_nonneg_right hP (by linarith : 0 ≤ log 2)
    rw [hH]
    linarith
  · have r := rate_three
    norm_num at hk hbR r
    rcases Nat.eq_zero_or_pos b with rfl | b0
    · norm_num at sb
      exact crude 0.255 (by norm_num) rate_three (by norm_num) (by norm_num; linarith)
    · obtain rfl : b = 1 := by omega
      exact critical (d := 1 - s) r (full (by norm_num)) (by linarith) (by norm_num at sb; linarith)
        (hg.imp (by norm_num) fun h => by norm_num at h; linarith) P0 g0
  · have r := rate_four
    norm_num at hk hbR r
    by_cases b1 : b ≤ 1
    · have : (b : ℝ) ≤ 1 := by exact_mod_cast b1
      exact crude 0.255 (by norm_num) rate_four (by norm_num) (by norm_num; linarith)
    · obtain rfl : b = 2 := by omega
      exact critical (d := 2 - s) r (full (by norm_num)) (by linarith) (by norm_num at sb; linarith)
        (hg.imp (by norm_num) fun h => by norm_num at h; linarith) P0 g0
  · have : (b : ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
    norm_num at hk
    exact crude 0.234 (by norm_num) rate_five (by norm_num) (by norm_num; linarith)
  · norm_num at hk
    by_cases b2 : b ≤ 2
    · have : (b : ℝ) ≤ 2 := by exact_mod_cast b2
      exact crude 0.22 (by norm_num) rate_six (by norm_num) (by norm_num; linarith)
    · obtain rfl : b = 3 := by omega
      have hP := none (by norm_num)
      have hH := full (by norm_num)
      have hs := sb' (by norm_num)
      have m5 : (4 : ℝ) < m := by norm_num at hs; linarith
      have m5' : (5 : ℝ) ≤ m := by
        have : 4 < m := by exact_mod_cast m5
        exact_mod_cast this
      exact crude 0.22 (by norm_num) rate_six (by norm_num) (by norm_num; linarith)
  · have : (b : ℝ) ≤ 3 := by exact_mod_cast (by omega : b ≤ 3)
    norm_num at hk
    exact crude 0.2 (by norm_num) rate_seven (by norm_num) (by norm_num; linarith)
  · have : (b : ℝ) ≤ 4 := by exact_mod_cast (by omega : b ≤ 4)
    norm_num at hk
    exact crude 0.2 (by norm_num) rate_eight (by norm_num) (by norm_num; linarith)

/-- **The loss without open pairs.** -/
theorem loss_le [Nonempty ι] {p : ι → J → ℝ} (hp : Valid p)
    (nofull : ∀ j, arity p j = 2 → ∑ i, p i j ≠ 1)
    (nopair : ∀ i j l, p i j ≠ 0 → p i l ≠ 0 → ∑ i, p i j < cap p j → ∑ i, p i l < cap p l → j = l) :
    loss p ≤ (Fintype.card ι - 1) * log 2 := by
  have log0 : 0 < log 2 := log_pos one_lt_two
  have k0 : 0 < Fintype.card ι := Fintype.card_pos
  have mass : ∑ j, ∑ i, p i j = Fintype.card ι := by
    rw [sum_comm]; simp [hp.row]
  have one : ∀ j, ∑ i, p i j ≤ 1 := fun j => (hp.col j).trans (cap_le_one p j)
  have col0 : ∀ j, 0 ≤ ∑ i, p i j := fun j => sum_nonneg fun i _ => hp.nonneg i j
  have big : ∀ j, ¬arity p j ≤ 2 → ∑ i, p i j ≤ 3 / 4 := fun j hj => by
    have := hp.col j
    rwa [cap, ite_eq_right hj] at this
  have ark : ∀ j, arity p j ≤ Fintype.card ι := fun j => card_le_univ _
  have rate0 : 0 ≤ rate (Fintype.card ι) := le_trans (by norm_num) (rate_all k0)
  have gbig : ∀ j, ¬arity p j ≤ 2 →
      (∑ i, p i j) * rate (Fintype.card ι) ≤ gain fun i => p i j :=
    fun j hj => gain_big (fun i => hp.nonneg i j) k0 (ark j) (big j hj)
  have g0 : ∀ j, 0 ≤ gain fun i => p i j := fun j => by
    by_cases hj : arity p j ≤ 2
    · exact gain_two (fun i => hp.nonneg i j) (one j) hj
    · exact (mul_nonneg (col0 j) rate0).trans (gbig j hj)
  have total : ∑ j, (gain fun i => p i j) = Fintype.card ι * log 2 - loss p := by
    simp only [gain]
    rw [sum_sub_distrib, ← sum_mul, mass, loss]
  suffices h : log 2 ≤ ∑ j, gain fun i => p i j by
    rw [total] at h
    linarith
  -- a full column with one entry is enough
  by_cases priv : ∃ j, arity p j ≤ 1 ∧ ∑ i, p i j = 1
  · obtain ⟨j, h1, h2⟩ := priv
    have h3 := gain_one (fun i => hp.nonneg i j) (one j) h1
    rw [h2, one_mul] at h3
    exact h3.trans (single_le_sum (f := fun j => gain fun i => p i j) (fun j _ => g0 j) (mem_univ j))
  push Not at priv
  let B : Finset J := {j | arity p j = 2}
  let A : Finset J := {j | ¬arity p j ≤ 2}
  let C : Finset J := {j | arity p j ≤ 1}
  have split : ∀ f : J → ℝ, ∑ j, f j = ∑ j ∈ A, f j + ∑ j ∈ C, f j + ∑ j ∈ B, f j := by
    intro f
    simp only [A, B, C, sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : arity p j ≤ 1
    · simp [h1, show arity p j ≤ 2 by omega, show arity p j ≠ 2 by omega]
    · by_cases h2 : arity p j = 2
      · simp [h2]
      · simp [h1, h2, show ¬arity p j ≤ 2 by omega]
  have openB : ∀ j ∈ B, ∑ i, p i j < cap p j := fun j hj => by
    have h2 : arity p j = 2 := (mem_filter.mp hj).2
    rw [cap, ite_eq_left h2.le]
    exact lt_of_le_of_ne (one j) (nofull j h2)
  have openC : ∀ j ∈ C, ∑ i, p i j < cap p j := fun j hj => by
    have h2 : arity p j ≤ 1 := (mem_filter.mp hj).2
    rw [cap, ite_eq_left (by omega)]
    exact lt_of_le_of_ne (one j) (priv j h2)
  -- the rows that meet a column with two entries
  let U : Finset ι := B.biUnion fun j => {i | p i j ≠ 0}
  have cardU : #U = 2 * #B := by
    rw [card_biUnion]
    · exact (sum_congr rfl fun j hj => (mem_filter.mp hj).2).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
    · intro j hj l hl hjl
      refine disjoint_left.mpr fun i hi hi' => hjl ?_
      exact nopair i j l (mem_filter.mp hi).2 (mem_filter.mp hi').2 (openB j hj) (openB l hl)
  have hb : 2 * #B ≤ Fintype.card ι := cardU ▸ card_le_univ U
  -- the other columns of these rows are full
  have closed : ∀ i ∈ U, ∀ j, p i j ≠ 0 → j ∉ B → ¬∑ i, p i j < cap p j := by
    intro i hi j hij hj hopen
    obtain ⟨l, hl, hi⟩ := mem_biUnion.mp hi
    exact hj (nopair i j l hij (mem_filter.mp hi).2 hopen (openB l hl) ▸ hl)
  have full : Fintype.card ι < 2 * #B + 3 → ∀ j ∈ A, ∑ i, p i j = 3 / 4 := by
    intro hk j hj
    have h3 : ¬arity p j ≤ 2 := (mem_filter.mp hj).2
    obtain ⟨i, hi, hi'⟩ : ∃ i ∈ U, p i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hd : Disjoint U ({i | p i j ≠ 0} : Finset ι) :=
        disjoint_left.mpr fun i hi hi' => (mem_filter.mp hi').2 (hcon i hi)
      have h4 := card_le_univ (U ∪ ({i | p i j ≠ 0} : Finset ι))
      rw [card_union_of_disjoint hd, cardU] at h4
      change _ + arity p j ≤ _ at h4
      omega
    have h4 := closed i hi j hi' fun h => h3 (mem_filter.mp h).2.le
    rw [cap, ite_eq_right h3] at h4
    exact le_antisymm (big j h3) (not_lt.mp h4)
  have none : Fintype.card ι = 2 * #B → ∑ j ∈ C, ∑ i, p i j = 0 := by
    intro hk
    have hU : U = univ := eq_univ_of_card U (by rw [cardU, hk])
    refine sum_eq_zero fun j hj => sum_eq_zero fun i _ => ?_
    by_contra hij
    refine closed i (hU ▸ mem_univ i) j hij (fun h => ?_) (openC j hj)
    have h1 : arity p j ≤ 1 := (mem_filter.mp hj).2
    have h2 : arity p j = 2 := (mem_filter.mp h).2
    omega
  have small : Fintype.card ι ≤ 2 → ∑ j ∈ A, ∑ i, p i j = 0 := fun hk =>
    sum_eq_zero fun j hj => absurd ((ark j).trans hk) (mem_filter.mp hj).2
  have hs : ∑ j ∈ B, ∑ i, p i j ≤ #B := by
    simpa using sum_le_sum fun j (_ : j ∈ B) => one j
  have hs' : 0 < #B → ∑ j ∈ B, ∑ i, p i j < #B := fun h => by
    simpa using sum_lt_sum_of_nonempty (card_pos.mp h) fun j hj =>
      (openB j hj).trans_le (cap_le_one p j)
  have hg : (#B - ∑ j ∈ B, ∑ i, p i j) / 2 ≤ ∑ j ∈ B, (gain fun i => p i j) ∨
      ∑ j ∈ B, ∑ i, p i j ≤ #B - 1 / 2 := by
    by_cases h : ∀ j ∈ B, 1 / 2 ≤ ∑ i, p i j
    · left
      have h2 := sum_le_sum fun j (hj : j ∈ B) => gain_two' (fun i => hp.nonneg i j) (one j)
        (show arity p j ≤ 2 from (mem_filter.mp hj).2.le) (h j hj)
      rw [← sum_div, sum_sub_distrib] at h2
      simpa using h2
    · right
      push Not at h
      obtain ⟨j, hj, h⟩ := h
      have h2 : ∑ l ∈ B.erase j, ∑ i, p i l ≤ #(B.erase j) := by
        simpa using sum_le_sum fun l (_ : l ∈ B.erase j) => one l
      have h3 : (#(B.erase j) : ℝ) = #B - 1 := by
        rw [card_erase_of_mem hj, Nat.cast_sub (card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
      rw [← add_sum_erase B _ hj]
      linarith
  have num := numbers (m := #A) k0 hb (by rw [← split, mass]) (sum_nonneg fun j _ => col0 j)
    (sum_nonneg fun j _ => col0 j) hs (sum_nonneg fun j _ => g0 j) small
    (fun hk => by rw [sum_congr rfl (full hk), sum_const, nsmul_eq_mul]) none hs' hg
  rw [split fun j => gain fun i => p i j]
  refine num.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · rw [sum_mul]
    exact sum_le_sum fun j hj => gbig j (mem_filter.mp hj).2
  · rw [sum_mul]
    exact sum_le_sum fun j hj => gain_one (fun i => hp.nonneg i j) (one j) (mem_filter.mp hj).2

/-- The bound without open pairs. -/
theorem bound_terminal [Nonempty ι] {p : ι → J → ℝ} (hp : Valid p)
    (nofull : ∀ j, arity p j = 2 → ∑ i, p i j ≠ 1)
    (nopair : ∀ i j l, p i j ≠ 0 → p i l ≠ 0 → ∑ i, p i j < cap p j → ∑ i, p i l < cap p l → j = l) :
    Bound p := by
  intro w hw
  have h1 := capacity hp.nonneg hp.row (fun j => (hp.col j).trans (cap_le_one p j)) hw
  have h2 := loss_le hp nofull nopair
  have g0 : 0 ≤ geo w p := prod_nonneg fun i _ => prod_nonneg fun j _ =>
    rpow_nonneg (div_nonneg (hw.1 i j) (hp.nonneg i j)) _
  have h3 : (2 : ℝ) ≤ 2 ^ Fintype.card ι * exp (-loss p) := by
    have e : (2 : ℝ) ^ Fintype.card ι = exp (Fintype.card ι * log 2) := by
      rw [← log_pow, exp_log (by positivity)]
    rw [e, ← exp_add]
    calc (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  calc 2 * geo w p ≤ 2 ^ Fintype.card ι * exp (-loss p) * geo w p :=
        mul_le_mul_of_nonneg_right h3 g0
    _ = 2 ^ Fintype.card ι * (exp (-loss p) * geo w p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end WeightedClasses
