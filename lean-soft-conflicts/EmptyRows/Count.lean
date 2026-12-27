import EmptyRows.Algebra
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Weighted choices with soft conflicts and empty rows

`κ v w ∈ [0, 1]` is the cost of the labels `v` and `w`. `cnt κ u m z A` is the sum over the choices
of at most one label from every row of `A`, with a factor `m v` for every chosen label, `z r` for
every empty row, and `1 - u * κ v w` for every pair of chosen labels. After `cnt_row` only the
recursion is used: choosing a label multiplies the mass of every other label by a factor.
-/

open Finset Function
open scoped Classical
namespace EmptyRows

variable {R : Type*} {L : R → Type*}

/-- The weight of a single row. -/
noncomputable def factor (m : (Σ r, L r) → ℝ) (z : R → ℝ) (A : Finset R) (r : R) :
    Option (L r) → ℝ
  | none => if r ∈ A then z r else 1
  | some a => if r ∈ A then m ⟨r, a⟩ else 0

/-- The factor of the label `v` with the choice in the row `r`. -/
noncomputable def hitF (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (v : Σ r, L r) (r : R)
    (o : Option (L r)) : ℝ :=
  o.elim 1 fun a => 1 - u * κ v ⟨r, a⟩

/-- The factor of two rows. -/
noncomputable def pairF (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (x : ∀ r, Option (L r))
    (r s : R) : ℝ :=
  (x r).elim 1 fun a => hitF κ u ⟨r, a⟩ s (x s)

/-- Masses after a mark `p`: every label is multiplied by `1 - u * p`. -/
noncomputable def hit (u : ℝ) (p m : (Σ r, L r) → ℝ) (v : Σ r, L r) : ℝ := m v * (1 - u * p v)

variable [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)]

/-- The weighted number of choices in the rows of `A`. -/
noncomputable def cnt (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) : ℝ :=
  ∑ x : ∀ r, Option (L r), (∏ r, factor m z A r (x r)) *
    ∏ p : R × R with p.1 < p.2, pairF κ u x p.1 p.2

/-- Costs between `0` and `1`, symmetric, and `0` inside a row. -/
structure Cost (κ : (Σ r, L r) → (Σ r, L r) → ℝ) : Prop where
  symm : ∀ v w, κ v w = κ w v
  nonneg : ∀ v w, 0 ≤ κ v w
  le : ∀ v w, κ v w ≤ 1
  row : ∀ v w, v.1 = w.1 → κ v w = 0

variable {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {u : ℝ} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

theorem sum_update (j : R) (F : (∀ r, Option (L r)) → ℝ) :
    ∑ x, F x = ∑ x, if x j = none then ∑ o, F (update x j o) else 0 := by
  rw [← sum_filter, ← sum_product' (f := fun x o ↦ F (update x j o))]
  refine sum_nbij' (fun x ↦ (update x j none, x j)) (fun p ↦ update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rintro ⟨x, o⟩ hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx
    simp [← hx]
  · simp

omit [∀ r, Fintype (L r)] in
theorem prod_factor_update {j : R} {x : ∀ r, Option (L r)} (hx : x j = none)
    (o : Option (L j)) : ∏ r, factor m z A r (update x j o r) =
      factor m z A j o * ∏ r, factor m z (A.erase j) r (x r) := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun r ↦ factor m z _ r (x r))
    (mem_univ j), update_self, hx]
  simp only [factor, notMem_erase, ite_false, one_mul]
  congr 1
  refine prod_congr rfl fun r hr ↦ ?_
  have hr' := ne_of_mem_erase hr
  rw [update_of_ne hr']
  cases x r <;> simp [hr']

omit [LinearOrder R] [∀ r, Fintype (L r)] in
theorem prod_factor_eq_zero {r : R} (hr : r ∉ A) {x : ∀ r, Option (L r)} (hx : x r ≠ none) :
    ∏ r, factor m z A r (x r) = 0 := by
  refine prod_eq_zero (mem_univ r) ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hx
  simp [ha, factor, hr]

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem pairF_symm (hκ : Cost κ) (x : ∀ r, Option (L r)) (r s : R) :
    pairF κ u x r s = pairF κ u x s r := by
  unfold pairF hitF
  cases x r <;> cases x s <;> simp [hκ.symm]

omit [∀ r, Fintype (L r)] in
/-- The factors of the pairs after choosing a label in the row `j`. -/
theorem prod_pair_update (hκ : Cost κ) {j : R} {x : ∀ r, Option (L r)} (hx : x j = none)
    (a : L j) : ∏ p : R × R with p.1 < p.2, pairF κ u (update x j (some a)) p.1 p.2 =
      (∏ p : R × R with p.1 < p.2, pairF κ u x p.1 p.2) * ∏ r, hitF κ u ⟨j, a⟩ r (x r) := by
  set f : R → ℝ := fun r => hitF κ u ⟨j, a⟩ r (x r) with hf
  have hj : f j = 1 := by simp [hf, hitF, hx]
  have e (p : R × R) (hp : p.1 < p.2) : pairF κ u (update x j (some a)) p.1 p.2 =
      pairF κ u x p.1 p.2 * ((if p.1 = j then f p.2 else 1) * if p.2 = j then f p.1 else 1) := by
    obtain ⟨r, s⟩ := p
    simp only at hp ⊢
    by_cases hr : r = j
    · subst hr
      have hs : s ≠ r := hp.ne'
      rw [ite_eq_left rfl, ite_eq_right hs]
      simp [pairF, hx, hf, update_of_ne hs]
    · by_cases hs : s = j
      · subst hs
        rw [ite_eq_right hr, ite_eq_left rfl, pairF_symm hκ, pairF_symm hκ x]
        simp [pairF, hx, hf, update_of_ne hr]
      · simp [pairF, hr, hs, update_of_ne]
  rw [prod_congr rfl fun p hp => e p (mem_filter.mp hp).2, prod_mul_distrib, prod_mul_distrib]
  congr 1
  have h1 : ∏ p : R × R with p.1 < p.2, (if p.1 = j then f p.2 else 1) =
      ∏ s, if j < s then f s else 1 := by
    rw [prod_filter, Fintype.prod_prod_type, prod_eq_single j]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  have h2 : ∏ p : R × R with p.1 < p.2, (if p.2 = j then f p.1 else 1) =
      ∏ s, if s < j then f s else 1 := by
    rw [prod_filter, Fintype.prod_prod_type_right, prod_eq_single j]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  rw [h1, h2, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  rcases lt_trichotomy j s with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [hj]
  · simp [h, h.not_gt]

/-- **Expansion at a row.** -/
theorem cnt_row (hκ : Cost κ) {j : R} (hj : j ∈ A) : cnt κ u m z A = z j * cnt κ u m z (A.erase j) +
    ∑ a, m ⟨j, a⟩ * cnt κ u (hit u (κ ⟨j, a⟩) m) z (A.erase j) := by
  rw [cnt, sum_update j]
  simp only [cnt, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x j = none
  · rw [ite_eq_left hx, Fintype.sum_option]
    congr 1
    · rw [prod_factor_update hx, show update x j none = x by rw [← hx, update_eq_self]]
      simp only [factor, hj, ite_true]
      ring
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [prod_factor_update hx, prod_pair_update hκ hx]
      simp only [show factor m z A j (some a) = m ⟨j, a⟩ from ite_eq_left hj]
      have : ∏ r, factor (hit u (κ ⟨j, a⟩) m) z (A.erase j) r (x r) =
          (∏ r, factor m z (A.erase j) r (x r)) * ∏ r, hitF κ u ⟨j, a⟩ r (x r) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun r _ => ?_
        cases x r <;> simp only [factor, hitF, hit, Option.elim] <;> split_ifs <;> ring
      rw [this]
      ring
  · rw [ite_eq_right hx]
    simp [prod_factor_eq_zero (notMem_erase j A) hx]

theorem cnt_insert (hκ : Cost κ) {j : R} (hj : j ∉ A) :
    cnt κ u m z (insert j A) = z j * cnt κ u m z A +
      ∑ a, m ⟨j, a⟩ * cnt κ u (hit u (κ ⟨j, a⟩) m) z A := by
  rw [cnt_row hκ (mem_insert_self j A), erase_insert hj]

theorem cnt_empty : cnt κ u m z ∅ = 1 := by
  rw [cnt, sum_eq_single fun _ ↦ none]
  · simp [pairF, factor]
  · intro x _ hx
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
    simp [prod_factor_eq_zero (notMem_empty r) hr]
  · simp

/-! ### Signs and monotonicity -/

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem hit_nonneg (hu : 0 ≤ u) (hu1 : u ≤ 1) {p : (Σ r, L r) → ℝ} (hp1 : ∀ v, p v ≤ 1)
    (hm : ∀ v, 0 ≤ m v) (v) : 0 ≤ hit u p m v :=
  mul_nonneg (hm v) (sub_nonneg.mpr ((mul_le_of_le_one_right hu (hp1 v)).trans hu1))

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem hit_mono (hu : 0 ≤ u) (hu1 : u ≤ 1) {p : (Σ r, L r) → ℝ} (hp1 : ∀ v, p v ≤ 1)
    {m m' : (Σ r, L r) → ℝ} (hm : ∀ v, m' v ≤ m v) (v) : hit u p m' v ≤ hit u p m v :=
  mul_le_mul_of_nonneg_right (hm v)
    (sub_nonneg.mpr ((mul_le_of_le_one_right hu (hp1 v)).trans hu1))

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem hit_le (hu : 0 ≤ u) {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hm : ∀ v, 0 ≤ m v) (v) : hit u p m v ≤ m v :=
  mul_le_of_le_one_right (hm v) (by linarith [mul_nonneg hu (hp v)])

theorem cnt_nonneg (hκ : Cost κ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hz : ∀ r, 0 ≤ z r) (A : Finset R) :
    ∀ m : (Σ r, L r) → ℝ, (∀ v, 0 ≤ m v) → 0 ≤ cnt κ u m z A := by
  induction A using Finset.induction_on with
  | empty => intro m _; rw [cnt_empty]; exact zero_le_one
  | insert j A hj ih =>
    intro m hm
    rw [cnt_insert hκ hj]
    exact add_nonneg (mul_nonneg (hz j) (ih m hm)) (sum_nonneg fun a _ =>
      mul_nonneg (hm _) (ih _ (hit_nonneg hu hu1 (hκ.le _) hm)))

theorem cnt_pos (hκ : Cost κ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (A : Finset R) : 0 < cnt κ u m z A := by
  induction A using Finset.induction_on with
  | empty => rw [cnt_empty]; exact zero_lt_one
  | insert j A hj ih =>
    rw [cnt_insert hκ hj]
    exact add_pos_of_pos_of_nonneg (mul_pos (hz j) ih) (sum_nonneg fun a _ =>
      mul_nonneg (hm _) (cnt_nonneg hκ hu hu1 (fun r => (hz r).le) A _
        (hit_nonneg hu hu1 (hκ.le _) hm)))

/-- Smaller masses lose, and they lose more if the empty weights are larger. -/
theorem cnt_loss (hκ : Cost κ) (hu : 0 ≤ u) (hu1 : u ≤ 1) {z z' : R → ℝ} (hz : ∀ r, 0 ≤ z r)
    (hzz : ∀ r, z r ≤ z' r) (A : Finset R) : ∀ m m' : (Σ r, L r) → ℝ, (∀ v, 0 ≤ m' v) →
      (∀ v, m' v ≤ m v) → 0 ≤ cnt κ u m z A - cnt κ u m' z A ∧
        cnt κ u m z A - cnt κ u m' z A ≤ cnt κ u m z' A - cnt κ u m' z' A ∧
        cnt κ u m z A ≤ cnt κ u m z' A := by
  have hz' : ∀ r, 0 ≤ z' r := fun r => (hz r).trans (hzz r)
  induction A using Finset.induction_on with
  | empty => intro m m' _ _; simp [cnt_empty]
  | insert j A hj ih =>
    intro m m' hm' hmm
    have hm : ∀ v, 0 ≤ m v := fun v => (hm' v).trans (hmm v)
    have hh (a : L j) := ih (hit u (κ ⟨j, a⟩) m) (hit u (κ ⟨j, a⟩) m')
      (hit_nonneg hu hu1 (hκ.le _) hm') (hit_mono hu hu1 (hκ.le _) hmm)
    have hp (a : L j) := cnt_nonneg hκ hu hu1 hz A _ (hit_nonneg hu hu1 (hκ.le ⟨j, a⟩) hm)
    obtain ⟨i1, i2, i3⟩ := ih m m' hm' hmm
    have hn := cnt_nonneg hκ hu hu1 hz A m hm
    have e (z : R → ℝ) : cnt κ u m z (insert j A) - cnt κ u m' z (insert j A) =
        z j * (cnt κ u m z A - cnt κ u m' z A) + ∑ a, (m' ⟨j, a⟩ *
          (cnt κ u (hit u (κ ⟨j, a⟩) m) z A - cnt κ u (hit u (κ ⟨j, a⟩) m') z A) +
          (m ⟨j, a⟩ - m' ⟨j, a⟩) * cnt κ u (hit u (κ ⟨j, a⟩) m) z A) := by
      rw [cnt_insert hκ hj, cnt_insert hκ hj, mul_sub, add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun a _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      exact add_nonneg (mul_nonneg (hz j) i1) (sum_nonneg fun a _ => add_nonneg
        (mul_nonneg (hm' _) (hh a).1) (mul_nonneg (sub_nonneg.mpr (hmm _)) (hp a)))
    · rw [e, e]
      refine add_le_add (mul_le_mul (hzz j) i2 i1 (hz' j)) (sum_le_sum fun a _ => add_le_add
        (mul_le_mul_of_nonneg_left (hh a).2.1 (hm' _))
        (mul_le_mul_of_nonneg_left (hh a).2.2 (sub_nonneg.mpr (hmm _))))
    · rw [cnt_insert hκ hj, cnt_insert hκ hj]
      exact add_le_add (mul_le_mul (hzz j) i3 hn (hz' j))
        (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hh a).2.2 (hm _))

/-- **Expansion in the empty weights.** -/
theorem cnt_add (hκ : Cost κ) (z d : R → ℝ) (A : Finset R) :
    ∀ m : (Σ r, L r) → ℝ, cnt κ u m (fun r => z r + d r) A =
      ∑ B ∈ A.powerset, (∏ i ∈ B, d i) * cnt κ u m z (A \ B) := by
  induction A using Finset.induction_on with
  | empty => intro m; simp [cnt_empty]
  | insert j A hj ih =>
    intro m
    rw [cnt_insert hκ hj, sum_powerset_insert hj, ih m]
    simp only [ih]
    have h1 : ∀ B ∈ A.powerset, (∏ i ∈ B, d i) * cnt κ u m z (insert j A \ B) =
        z j * ((∏ i ∈ B, d i) * cnt κ u m z (A \ B)) + ∑ a, m ⟨j, a⟩ *
          ((∏ i ∈ B, d i) * cnt κ u (hit u (κ ⟨j, a⟩) m) z (A \ B)) := by
      intro B hB
      have hjB : j ∉ B := fun h => hj (mem_powerset.mp hB h)
      rw [insert_sdiff_of_notMem _ hjB, cnt_insert hκ (fun h => hj (mem_sdiff.mp h).1),
        mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun a _ => by ring
    have h2 : ∀ B ∈ A.powerset, (∏ i ∈ insert j B, d i) * cnt κ u m z (insert j A \ insert j B) =
        d j * ((∏ i ∈ B, d i) * cnt κ u m z (A \ B)) := by
      intro B hB
      have hjB : j ∉ B := fun h => hj (mem_powerset.mp hB h)
      rw [prod_insert hjB, insert_sdiff_insert, sdiff_insert_of_notMem hj]
      ring
    have h3 : ∑ B ∈ A.powerset, ∑ a, m ⟨j, a⟩ * ((∏ i ∈ B, d i) *
        cnt κ u (hit u (κ ⟨j, a⟩) m) z (A \ B)) = ∑ a, m ⟨j, a⟩ * ∑ B ∈ A.powerset,
          (∏ i ∈ B, d i) * cnt κ u (hit u (κ ⟨j, a⟩) m) z (A \ B) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => (mul_sum ..).symm
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← mul_sum, h3]
    ring

/-- **Freeing the marks.** `m₀` are the unmarked and `m₁` the marked masses. If the marked labels
lose their costs, they act like additional empty weight. The gain grows at least linearly in the
factor `s` of the marked masses. -/
theorem free_gain (hκ : Cost κ) (hu : 0 ≤ u) (hu1 : u ≤ 1) {q : R → ℝ} (hz : ∀ r, 0 ≤ z r)
    (hq : ∀ r, 0 ≤ q r) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (A : Finset R) :
    ∀ m₀ m₁ : (Σ r, L r) → ℝ, (∀ v, 0 ≤ m₀ v) → (∀ v, 0 ≤ m₁ v) →
      (∀ r, ∑ a, m₁ ⟨r, a⟩ ≤ q r) →
      0 ≤ cnt κ u m₀ (fun r => z r + q r) A - cnt κ u (fun v => m₀ v + m₁ v) z A ∧
      cnt κ u m₀ (fun r => z r + s * q r) A - cnt κ u (fun v => m₀ v + s * m₁ v) z A ≤
        s * (cnt κ u m₀ (fun r => z r + q r) A - cnt κ u (fun v => m₀ v + m₁ v) z A) := by
  have hzs (r) : 0 ≤ z r + s * q r := add_nonneg (hz r) (mul_nonneg hs (hq r))
  have hsq (r) : z r + s * q r ≤ z r + q r := by
    linarith [mul_le_of_le_one_left (hq r) hs1]
  induction A using Finset.induction_on with
  | empty => intro m₀ m₁ _ _ _; simp [cnt_empty]
  | insert j A hj ih =>
    intro m₀ m₁ h0 h1 hq1
    have eh (t : ℝ) (a : L j) : hit u (κ ⟨j, a⟩) (fun v => m₀ v + t * m₁ v) =
        fun v => hit u (κ ⟨j, a⟩) m₀ v + t * hit u (κ ⟨j, a⟩) m₁ v := by
      funext v; unfold hit; ring
    have eh1 (a : L j) : hit u (κ ⟨j, a⟩) (fun v => m₀ v + m₁ v) =
        fun v => hit u (κ ⟨j, a⟩) m₀ v + hit u (κ ⟨j, a⟩) m₁ v := by
      funext v; unfold hit; ring
    have hh (a : L j) := ih (hit u (κ ⟨j, a⟩) m₀) (hit u (κ ⟨j, a⟩) m₁)
      (hit_nonneg hu hu1 (hκ.le _) h0) (hit_nonneg hu hu1 (hκ.le _) h1)
      (fun r => (sum_le_sum fun b _ => hit_le hu (hκ.nonneg _) h1 _).trans (hq1 r))
    have hl (a : L j) := cnt_loss hκ hu hu1 hzs hsq A m₀ (hit u (κ ⟨j, a⟩) m₀)
      (hit_nonneg hu hu1 (hκ.le _) h0) (hit_le hu (hκ.nonneg _) h0)
    obtain ⟨i1, i2⟩ := ih m₀ m₁ h0 h1 hq1
    have hF := (cnt_loss hκ hu hu1 hzs hsq A m₀ m₀ h0 fun _ => le_rfl).2.2
    have hF0 := cnt_nonneg hκ hu hu1 hzs A m₀ h0
    set F := fun t : ℝ => cnt κ u m₀ (fun r => z r + t * q r) A
    -- the three kinds of terms
    have e (z₁ : R → ℝ) (t : ℝ) (hz₁ : z₁ j = z j + t * q j) (M : (Σ r, L r) → ℝ)
        (hM : ∀ v, M v = m₀ v + t * m₁ v) :
        cnt κ u m₀ z₁ (insert j A) - cnt κ u M z (insert j A) =
        z j * (cnt κ u m₀ z₁ A - cnt κ u M z A) +
          ∑ a, m₀ ⟨j, a⟩ * (cnt κ u (hit u (κ ⟨j, a⟩) m₀) z₁ A -
            cnt κ u (hit u (κ ⟨j, a⟩) M) z A) +
          t * ((q j - ∑ a, m₁ ⟨j, a⟩) * cnt κ u m₀ z₁ A +
            ∑ a, m₁ ⟨j, a⟩ * ((cnt κ u m₀ z₁ A - cnt κ u (hit u (κ ⟨j, a⟩) m₀) z₁ A) +
              (cnt κ u (hit u (κ ⟨j, a⟩) m₀) z₁ A - cnt κ u (hit u (κ ⟨j, a⟩) M) z A))) := by
      rw [cnt_insert hκ hj, cnt_insert hκ hj, hz₁]
      simp only [hM, sub_add_sub_cancel, mul_sub, add_mul, sum_add_distrib, sum_sub_distrib,
        sub_mul, sum_mul, mul_sum]
      simp only [mul_assoc]
      ring
    rw [e (fun r => z r + q r) 1 (by simp) (fun v => m₀ v + m₁ v) (fun v => by simp),
      e (fun r => z r + s * q r) s rfl (fun v => m₀ v + s * m₁ v) (fun v => rfl)]
    simp only [eh, eh1]
    have hqj := sub_nonneg.mpr (hq1 j)
    have hF1 := hF0.trans hF
    have T : 0 ≤ (q j - ∑ a, m₁ ⟨j, a⟩) * cnt κ u m₀ (fun r => z r + q r) A +
        ∑ a, m₁ ⟨j, a⟩ * ((cnt κ u m₀ (fun r => z r + q r) A -
          cnt κ u (hit u (κ ⟨j, a⟩) m₀) (fun r => z r + q r) A) +
          (cnt κ u (hit u (κ ⟨j, a⟩) m₀) (fun r => z r + q r) A -
          cnt κ u (fun v => hit u (κ ⟨j, a⟩) m₀ v + hit u (κ ⟨j, a⟩) m₁ v) z A)) :=
      add_nonneg (mul_nonneg hqj hF1) (sum_nonneg fun a _ => mul_nonneg (h1 _)
        (add_nonneg ((hl a).1.trans (hl a).2.1) (hh a).1))
    constructor
    · rw [one_mul]
      exact add_nonneg (add_nonneg (mul_nonneg (hz j) i1)
        (sum_nonneg fun a _ => mul_nonneg (h0 _) (hh a).1)) T
    · rw [one_mul, mul_add s (_ + _), mul_add s (z j * _)]
      refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left ?_ hs)
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left i2 (hz j)
      · rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hh a).2 (h0 _)
      · refine add_le_add (mul_le_mul_of_nonneg_left hF hqj) (sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (add_le_add (hl a).2.1 ?_) (h1 _))
        exact (hh a).2.trans (mul_le_of_le_one_left (hh a).1 hs1)

end EmptyRows
