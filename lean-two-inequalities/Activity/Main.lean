import Activity.Avoid
import Activity.Scalar
import CheckFree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Occupancy and partition bounds in the original normalization

The definitions `IsSystem`, `IsChoice`, `weight` and `count` are those of `Definitions.lean`.
At activity `t` a label `v` has weight `t * m v`, and an empty row has weight `1`.
-/

open Finset
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The weighted number of partial choices at activity `t`. -/
noncomputable def Z (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (t : ℝ) : ℝ :=
  count G (fun v => t * m v) (fun _ => 1) univ

/-- The probability that row `i` contains a chosen label. -/
noncomputable def occupancy (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (t : ℝ) (i : R) :
    ℝ := (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v => t * m v) (fun _ => 1) univ x) /
      Z G m t

/-- The scalar condition of the uncapped threshold, in terms of the activity. -/
def Below (t : ℝ) : Prop := t / √(1+4*t) ≤ Real.log ((1+√(1+4*t))/2)

/-! ### The scalar threshold -/

/-- The positive parameter `r` with `t = r(1+r)`. -/
noncomputable def par (t : ℝ) : ℝ := (√(1+4*t) - 1)/2

theorem par_spec {t : ℝ} (ht : 0 < t) :
    0 < par t ∧ par t * (1 + par t) = t ∧ 1 + 2*par t = √(1+4*t) ∧ 1 + par t = (1+√(1+4*t))/2 := by
  have h : √(1+4*t)^2 = 1+4*t := Real.sq_sqrt (by linarith)
  have h1 : 1 < √(1+4*t) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  unfold par
  exact ⟨by linarith, by nlinarith, by ring, by ring⟩

theorem below_iff {t : ℝ} (ht : 0 < t) : Below t ↔ rate (par t) ≤ Real.log (1 + par t) := by
  obtain ⟨-, h1, h2, h3⟩ := par_spec ht
  unfold Below rate
  rw [h1, h2, h3]

/-- There is a unique threshold. -/
theorem exists_threshold : ∃ τ : ℝ, 0 < τ ∧ ∀ t, 0 < t → (Below t ↔ t ≤ τ) := by
  obtain ⟨s, hs, h⟩ := NTUpper.infinite_threshold
  refine ⟨s*(1+s), by positivity, fun t ht => ?_⟩
  obtain ⟨hp, h1, -, -⟩ := par_spec ht
  rw [below_iff ht, rate, (h _ hp).2]
  constructor
  · intro hle
    nlinarith
  · intro hle
    by_contra hn
    push Not at hn
    nlinarith

theorem Below.mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (h : Below t) : Below s := by
  obtain ⟨τ, -, hτ⟩ := exists_threshold
  exact (hτ s hs).mpr (hst.trans ((hτ t (hs.trans_le hst)).mp h))

/-- Activity two is inside the range. -/
theorem below_two : Below 2 := by
  unfold Below
  rw [show (1:ℝ)+4*2 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num
  linarith [Real.log_two_gt_d9]

/-- Activity three is inside the range. -/
theorem below_three : Below 3 := by
  have h2 : √(1+4*3)^2 = 13 := by rw [Real.sq_sqrt] <;> norm_num
  have h0 : 0 ≤ √(1+4*3) := Real.sqrt_nonneg _
  unfold Below
  generalize √(1+4*3) = y at h2 h0
  have lo : (3.6055:ℝ) < y := by nlinarith
  have hx : 3 / y ≤ 0.83207 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine hx.trans ?_
  rw [Real.le_log_iff_exp_le (by linarith)]
  -- `exp 0.83207 ≤ 2.30275`
  have h := Real.exp_bound' (x := 0.83207) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  refine h.trans (le_trans ?_ (show (2.30275:ℝ) ≤ (1+y)/2 by linarith))
  norm_num [sum_range_succ, Nat.factorial]

/-! ### Splitting on one row -/

theorem isSystem_partial (hG : IsSystem G m) : Partial G m where
  nonneg := hG.nonneg
  rows r := (hG.rows r).le
  load := CheckFree.load hG

theorem fcount_scale (c : ℝ) (z : R → ℝ) (A : Finset R) :
    FreeLabel.count G (fun v => c * m v) (fun r => c * z r) A = c^#A * FreeLabel.count G m z A := by
  simp only [FreeLabel.count, FreeLabel.total, mul_one, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_ite, mul_zero]
  congr 1
  have hc : c^#A = ∏ r, if r ∈ A then c else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [hc, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  cases x r <;> by_cases h : r ∈ A <;> simp [FreeLabel.factor, h]

theorem Z_eq {t : ℝ} (ht : 0 < t) : Z G m t =
    t^Fintype.card R * FreeLabel.count G m (fun _ => 1/t) univ := by
  rw [Z, CheckFree.count_eq_count, ← card_univ, ← fcount_scale]
  congr 1
  funext r
  rw [mul_one_div_cancel ht.ne']

theorem Z_pos (hm : ∀ v, 0 ≤ m v) {t : ℝ} (ht : 0 ≤ t) : 0 < Z G m t := by
  rw [Z, CheckFree.count_eq_count]
  exact FreeLabel.count_pos (fun v => mul_nonneg ht (hm v)) (fun _ => one_pos) _

/-- Occupancy as the complement of the weight with the row empty. -/
theorem occupancy_eq (hm : ∀ v, 0 ≤ m v) {t : ℝ} (ht : 0 < t) (i : R) :
    occupancy G m t i = 1 - 1/t * FreeLabel.count G m (fun _ => 1/t) (univ.erase i) /
      FreeLabel.count G m (fun _ => 1/t) univ := by
  have hZ := Z_pos (G := G) hm ht.le
  have hC := FreeLabel.count_pos (G := G) hm (fun _ : R => one_div_pos.mpr ht) univ
  have hsum : (∑ x with IsChoice G univ x ∧ x i ≠ none,
      weight (fun v => t * m v) (fun _ => 1) univ x) = Z G m t -
        FreeLabel.count G (fun v => t * m v) (fun _ => 1) (univ.erase i) := by
    have e1 : (∑ x with IsChoice G univ x ∧ x i ≠ none,
        weight (fun v => t * m v) (fun _ => 1) univ x) =
        FreeLabel.total G (fun v => t * m v) (fun _ => 1) univ
          (fun x => 1 + -1 * (if x i = none then 1 else 0)) := by
      rw [← CheckFree.sum_eq_total, ← filter_filter, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x i = none <;> simp [h]
    have e2 : FreeLabel.total G (fun v => t * m v) (fun _ => 1) univ
        (fun x => if x i = none then 1 else 0) =
        FreeLabel.count G (fun v => t * m v) (fun _ => 1) (univ.erase i) := by
      rw [FreeLabel.total_eq (mem_univ i)]
      simp [FreeLabel.total, FreeLabel.count]
    rw [e1, FreeLabel.total_add, FreeLabel.total_const_mul, e2, Z, CheckFree.count_eq_count]
    simp only [FreeLabel.count]
    ring
  have hE : FreeLabel.count G (fun v => t * m v) (fun _ => 1) (univ.erase i) =
      t^(Fintype.card R) * (1/t * FreeLabel.count G m (fun _ => 1/t) (univ.erase i)) := by
    have h := fcount_scale (G := G) (m := m) t (fun _ => 1/t) (univ.erase i)
    rw [mul_one_div_cancel ht.ne', card_erase_of_mem (mem_univ i), card_univ] at h
    have hcard : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [h]
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨_, (Nat.succ_pred_eq_of_pos hcard).symm⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [occupancy, hsum, sub_div, div_self hZ.ne', hE, Z_eq ht,
    mul_div_mul_left _ _ (pow_pos ht _).ne']

/-- **Row occupancy.** Up to and including the uncapped threshold, every row of every finite full
system is occupied with probability strictly above the infinite-ring value. There is no
restriction on how the conflicts of a label are distributed. -/
theorem occupancy_gt (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hB : Below t) (i : R) :
    1 - 1/√(1+4*t) < occupancy G m t i := by
  obtain ⟨hp, h1, h2, h3⟩ := par_spec ht
  have hfull (r : R) : mass m r = 2 := hG.rows r
  have hvac : vac (par t) m = fun _ => 1/t := by
    funext r
    simp only [vac, h1, hfull, sub_self, mul_zero, add_zero]
  have h := (deletion hp (mem_univ i) (avoid hp ((below_iff ht).mp hB) _)
    (isSystem_partial hG)).2 (by rw [hfull]; norm_num) fun r _ => hfull r
  rw [hvac] at h
  have hC := FreeLabel.count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
  rw [occupancy_eq hG.nonneg ht]
  refine sub_lt_sub_left ?_ _
  rw [div_lt_iff₀ hC]
  calc _ < 1/t * (rate (par t) * FreeLabel.count G m (fun _ => 1/t) univ) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by
        rw [rate, h1, h2]
        field_simp

/-! ### Integration in the activity -/

/-- The number of occupied rows of a choice. -/
noncomputable def size (x : ∀ r, Option (L r)) : ℕ := #{r | x r ≠ none}

omit [∀ r, Fintype (L r)] in
theorem weight_scale (t : ℝ) (x : ∀ r, Option (L r)) :
    weight (fun v => t * m v) (fun _ => 1) univ x = t^size x * weight m (fun _ => 1) univ x := by
  rw [weight, weight, size, ← prod_const, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  cases x r <;> simp

theorem Z_sum (t : ℝ) : Z G m t =
    ∑ x with IsChoice G univ x, t^size x * weight m (fun _ => 1) univ x := by
  rw [Z, count]
  exact sum_congr rfl fun x _ => weight_scale t x

/-- The logarithmic derivative is the expected number of occupied rows. -/
theorem hasDerivAt_Z (hm : ∀ v, 0 ≤ m v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Z G m) (Z G m t * (∑ i, occupancy G m t i) / t) t := by
  have h : HasDerivAt (fun t => ∑ x with IsChoice G univ x,
      t^size x * weight m (fun _ => 1) univ x)
      (∑ x with IsChoice G univ x,
        ((size x : ℝ) * t^(size x - 1)) * weight m (fun _ => 1) univ x) t :=
    HasDerivAt.fun_sum fun x _ => (hasDerivAt_pow _ _).mul_const _
  have hZ : Z G m = fun t => ∑ x with IsChoice G univ x,
      t^size x * weight m (fun _ => 1) univ x := funext Z_sum
  have hpos := Z_pos (G := G) hm ht.le
  rw [hZ]
  convert h using 1
  rw [← hZ, eq_comm, eq_div_iff ht.ne', sum_mul, mul_sum]
  have e (i : R) : Z G m t * occupancy G m t i = ∑ x with IsChoice G univ x,
      if x i ≠ none then t^size x * weight m (fun _ => 1) univ x else 0 := by
    rw [occupancy, mul_div_cancel₀ _ hpos.ne', ← filter_filter, sum_filter]
    exact sum_congr rfl fun x _ => by rw [weight_scale]
  rw [sum_congr rfl fun i _ => e i, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← size]
  rcases Nat.eq_zero_or_pos (size x) with h0 | h0
  · simp [h0]
  · obtain ⟨n, hn⟩ : ∃ n, size x = n+1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    ring

/-- The growth rate of the infinite ring per half row. -/
noncomputable def root (t : ℝ) : ℝ := (1+√(1+4*t))/2

theorem hasDerivAt_root {t : ℝ} (ht : 0 ≤ t) : HasDerivAt root (1/√(1+4*t)) t := by
  have h1 : (1+4*t) ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' t).const_mul 4).const_add 1).sqrt h1).const_add 1 |>.div_const 2
  exact (show HasDerivAt root _ t from h).congr_deriv (by ring)

/-- **Monotone comparison.** `Z(t) / root(t)^(2n)` increases strictly from one up to the
threshold. -/
theorem ratio_strictMono [Nonempty R] (hG : IsSystem G m) {T : ℝ} (hB : Below T) :
    StrictMonoOn (fun t => Real.log (Z G m t) - 2 * Fintype.card R * Real.log (root t))
      (Set.Icc 0 T) := by
  have hr (t : ℝ) : 0 < root t := by unfold root; positivity
  have hcZ : Continuous (Z G m) := by
    rw [show Z G m = _ from funext Z_sum]
    fun_prop
  have hcr : Continuous root := by unfold root; fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) ?_ ?_
  · intro t ht
    exact ((hcZ.continuousAt.log (Z_pos hG.nonneg ht.1).ne').sub
      (continuousAt_const.mul (hcr.continuousAt.log (hr t).ne'))).continuousWithinAt
  · rw [interior_Icc]
    intro t ht
    have h0 := ht.1
    have hZ := Z_pos (G := G) hG.nonneg h0.le
    have hd : HasDerivAt
        (fun t => Real.log (Z G m t) - 2 * Fintype.card R * Real.log (root t)) _ t :=
      ((hasDerivAt_Z hG.nonneg h0).log hZ.ne').sub
        (((hasDerivAt_root h0.le).log (hr t).ne').const_mul _)
    rw [hd.deriv]
    have hs : ∑ _i : R, (1 - 1/√(1+4*t)) < ∑ i, occupancy G m t i :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        occupancy_gt hG h0 (hB.mono h0 ht.2.le) i
    rw [sum_const, card_univ, nsmul_eq_mul] at hs
    have hq : √(1+4*t)^2 = 1+4*t := Real.sq_sqrt (by linarith)
    have hq0 : 0 < √(1+4*t) := Real.sqrt_pos.mpr (by linarith)
    have e1 : 1/√(1+4*t) / root t = (1 - 1/√(1+4*t)) / (2*t) := by
      unfold root
      field_simp
      nlinarith
    have e2 : Z G m t * (∑ i, occupancy G m t i) / t / Z G m t = (∑ i, occupancy G m t i) / t := by
      field_simp
    rw [e1, e2, show 2 * (Fintype.card R : ℝ) * ((1 - 1/√(1+4*t)) / (2*t)) =
      Fintype.card R * (1 - 1/√(1+4*t)) / t by field_simp, ← sub_div]
    exact div_pos (sub_pos.mpr hs) h0

/-- **Partition bound.** -/
theorem root_pow_lt [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hB : Below t) :
    root t ^ (2 * Fintype.card R) < Z G m t := by
  have h := ratio_strictMono hG hB ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hr : 0 < root t := by unfold root; positivity
  have h0 : Z G m 0 = 1 := by
    rw [Z, CheckFree.count_eq_count]
    simp only [zero_mul]
    have := count_add (R := R) G (fun _ => 1) (fun _ => 0) univ (fun _ : Σ r, L r => (0:ℝ))
    rw [FreeLabel.count, FreeLabel.total, sum_eq_single fun _ => none]
    · simp [FreeLabel.Compatible, FreeLabel.factor]
    · intro x _ hx
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hr
      rw [prod_eq_zero (mem_univ r) (by simp [ha, FreeLabel.factor])]
      simp
    · simp
  have hr0 : root 0 = 1 := by unfold root; norm_num
  simp only [h0, hr0, Real.log_one, mul_zero, sub_zero, sub_pos] at h
  rw [← Real.log_lt_log_iff (by positivity) (Z_pos hG.nonneg ht.le), Real.log_pow]
  exact_mod_cast h

/-- Partial independent transversals: rows of `2d` vertices, at most `d` neighbours outside the
row. Weighting each chosen vertex by `2/d`, the total exceeds `4^n`. -/
theorem graph_four_pow [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (4:ℝ)^Fintype.card R < ∑ x with IsChoice G univ x, (2/d : ℝ)^size x := by
  have h := root_pow_lt (CheckFree.isSystem_of_graph hd G rows degree) (by norm_num) below_two
  have hr : root 2 = 2 := by
    unfold root
    rw [show (1:ℝ)+4*2 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hr, pow_mul, Z_sum] at h
  norm_num only at h
  refine h.trans_eq (sum_congr rfl fun x _ => ?_)
  have := weight_scale (m := fun _ : Σ r, L r => (1:ℝ)) (1/d : ℝ) x
  simp only [mul_one] at this
  rw [this, ← mul_assoc, ← mul_pow, mul_one_div]
  rw [weight, prod_eq_one fun r _ => by cases x r <;> rfl, mul_one]

end Neutral
