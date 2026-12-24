module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PerfectRows.Bethe
public import PerfectRows.Tuples

/-!
# The Bethe entropy as a series

The vertices are divided into rows, which are cliques. `hasSum_bethe`: the difference between the
sum of the entropies of the rows and `bethe K x` is a sum over all tuples whose entries form a clique
in at least two rows. `entropy_sub_bethe_le` bounds it by the weight of the conflicts.
-/

@[expose] public noncomputable section
open Finset Filter Topology Real
open scoped Classical
namespace PerfectRows

/-- The coefficients of the series, for tuples of length `k + 2`. -/
def coeff (k : ℕ) : ℝ := 1 / ((k + 2) * (k + 1))

theorem coeff_nonneg (k : ℕ) : 0 ≤ coeff k := by unfold coeff; positivity

theorem hasSum_coeff : HasSum coeff 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg coeff_nonneg]
  have h : ∀ n : ℕ, ∑ i ∈ range n, coeff i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, coeff]
      push_cast
      field_simp
      ring
  simp only [h]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_sub 1

theorem hasSum_log {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ => t ^ (k + 1) / (k + 1)) (-log (1 - t)) :=
  hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, h1⟩)

theorem hasSum_negMulLog {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    HasSum (fun k => coeff k * t ^ (k + 2)) (t - negMulLog (1 - t)) := by
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hasSum_coeff
  have h2 := hasSum_log h0 h1
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  have h4 := (h2.mul_left t).sub h3
  convert h4 using 1
  · ext k
    unfold coeff
    push_cast
    field_simp
    ring
  · simp [negMulLog]
    ring

theorem hasSum_all : HasSum (fun k => coeff k * (4 - 8 * (1 / 2 : ℝ) ^ (k + 2))) (4 * log 2) := by
  have h := (hasSum_coeff.mul_left 4).sub
    ((hasSum_negMulLog (t := 1 / 2) (by norm_num) (by norm_num)).mul_left 8)
  have h2 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  convert h using 1
  · ext k; ring
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, negMulLog, h2]; ring

theorem hasSum_one :
    HasSum (fun k : ℕ => coeff k * (4 * (k + 2 : ℕ) * (1 / 2 : ℝ) ^ (k + 2))) (2 * log 2) := by
  have h := (hasSum_log (t := 1 / 2) (by norm_num) (by norm_num)).mul_left 2
  have h2 : log (1 - 1 / 2 : ℝ) = -log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
  rw [h2, neg_neg] at h
  convert h using 1
  ext k
  unfold coeff
  push_cast
  rw [pow_succ _ (k + 1)]
  field_simp
  ring

variable {V ι : Type*} [Fintype V] [Fintype ι] {K : SimpleGraph V} {row : V → ι} {x : V → ℝ}

theorem sum_alternating (g : V → ℝ) :
    ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * ∑ v ∈ B, g v = ∑ v, g v := by
  have h : ∀ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * ∑ v ∈ B, g v =
      ∑ v, if A = {v} then g v else 0 := by
    intro A _
    have h1 : ∀ B : Finset V, ∑ v ∈ B, g v = ∑ v, (if {v} ⊆ B then 1 else 0) * g v := fun B => by
      simp
    simp only [h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [← mul_assoc]
    rw [← sum_mul, alternating, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq', ite_eq_left (mem_cliques.mpr ⟨singleton_nonempty v, isClique_one v⟩)]

theorem pow_sum (B : Finset V) (m : ℕ) : (∑ v ∈ B, x v) ^ m =
    ∑ f : Fin m → V, (if univ.image f ⊆ B then 1 else 0) * ∏ i, x (f i) := by
  have h : ∑ v ∈ B, x v = ∑ v, if v ∈ B then x v else 0 := by rw [sum_ite_mem, univ_inter]
  rw [h, Fintype.sum_pow]
  refine sum_congr rfl fun f _ => ?_
  have h2 : (∀ i ∈ univ, f i ∈ B) ↔ univ.image f ⊆ B := image_subset_iff.symm
  rw [prod_ite_zero, ite_mul, one_mul, zero_mul]
  by_cases h3 : univ.image f ⊆ B
  · rw [ite_eq_left h3, ite_eq_left (h2.mpr h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (h2.mp h)]

/-- The entries of `f` form a clique and are not all in one row. -/
def Multi (K : SimpleGraph V) (row : V → ι) {m : ℕ} (f : Fin m → V) : Prop :=
  (∀ i j, f i ≠ f j → K.Adj (f i) (f j)) ∧ ¬∀ i j, row (f i) = row (f j)

/-- The weight of all tuples of length `m` that form a clique in at least two rows. -/
def tuples (K : SimpleGraph V) (row : V → ι) (x : V → ℝ) (m : ℕ) : ℝ :=
  ∑ f : Fin m → V, if Multi K row f then ∏ i, x (f i) else 0

theorem sum_cliques_pow (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) {m : ℕ} (hm : 0 < m) :
    ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * (∑ v ∈ B, x v) ^ m =
      tuples K row x m + Fintype.card ι := by
  have : NeZero m := ⟨hm.ne'⟩
  have h2 : ∀ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * (∑ v ∈ B, x v) ^ m =
      ∑ f : Fin m → V, if A = univ.image f then ∏ i, x (f i) else 0 := by
    intro A _
    simp only [pow_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    simp only [← mul_assoc]
    rw [← sum_mul, alternating, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl h2, sum_comm]
  simp only [sum_ite_eq']
  have h3 : ∀ f : Fin m → V, univ.image f ∈ cliques K ↔ ∀ i j, f i ≠ f j → K.Adj (f i) (f j) := by
    intro f
    rw [mem_cliques]
    constructor
    · exact fun h i j hij => h.2 (by simp) (by simp) hij
    · refine fun h => ⟨univ_nonempty.image f, fun a ha b hb hab => ?_⟩
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact h i j hab
  have h4 : (Fintype.card ι : ℝ) =
      ∑ f : Fin m → V, if ∀ i j, row (f i) = row (f j) then ∏ i, x (f i) else 0 := by
    have h5 : ∀ r, ∑ f : Fin m → V, (if ∀ i, row (f i) = r then ∏ i, x (f i) else 0) = 1 := by
      intro r
      have h6 := h1 r
      rw [sum_filter] at h6
      have h7 := Fintype.sum_pow (fun v => if row v = r then x v else 0) m
      rw [h6, one_pow] at h7
      rw [h7]
      exact sum_congr rfl fun f _ => by rw [prod_ite_zero]; simp
    calc (Fintype.card ι : ℝ) = ∑ r : ι, ∑ f : Fin m → V,
          (if ∀ i, row (f i) = r then ∏ i, x (f i) else 0) := by simp [h5]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        by_cases h6 : ∀ i j, row (f i) = row (f j)
        · rw [ite_eq_left h6, sum_eq_single (row (f 0))]
          · rw [ite_eq_left fun i => h6 i 0]
          · exact fun r _ hr => ite_eq_right fun h7 => hr (h7 0).symm
          · exact fun h => absurd (mem_univ _) h
        · rw [ite_eq_right h6]
          exact sum_eq_zero fun r _ => ite_eq_right fun h7 => h6 fun i j => (h7 i).trans (h7 j).symm
  rw [h4, tuples, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h5 : ∀ i j, row (f i) = row (f j)
  · rw [ite_eq_left ((h3 f).mpr fun i j hij => hrow _ _ hij (h5 i j)),
      ite_eq_right fun h : Multi K row f => h.2 h5, ite_eq_left h5, zero_add]
  · rw [ite_eq_right h5, add_zero]
    exact if_congr ((h3 f).trans ⟨fun h => ⟨h, h5⟩, fun h => h.1⟩) rfl rfl

theorem hasSum_bethe (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) (hx : Poly K x) :
    HasSum (fun k => coeff k * tuples K row x (k + 2)) (∑ v, negMulLog (x v) - bethe K x) := by
  have h2 : HasSum (fun k => ∑ A ∈ cliques K, ∑ B ∈ A.powerset,
      sgn A B * (coeff k * (∑ v ∈ B, x v) ^ (k + 2)))
      (∑ A ∈ cliques K, ∑ B ∈ A.powerset,
        sgn A B * (∑ v ∈ B, x v - negMulLog (1 - ∑ v ∈ B, x v))) :=
    hasSum_sum fun A hA => hasSum_sum fun B hB =>
      (hasSum_negMulLog (sum_nonneg fun v _ => hx.1 v) (hx.2 B
        (isClique_mono (mem_cliques.mp hA).2 (mem_powerset.mp hB)))).mul_left _
  have h3 := h2.sub (hasSum_coeff.mul_left (Fintype.card ι : ℝ))
  convert h3 using 1
  · ext k
    have h4 := sum_cliques_pow hrow h1 (m := k + 2) (by omega)
    have h5 : ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * (coeff k * (∑ v ∈ B, x v) ^ (k + 2)) =
        coeff k * ∑ A ∈ cliques K, ∑ B ∈ A.powerset, sgn A B * (∑ v ∈ B, x v) ^ (k + 2) := by
      simp only [mul_sum]
      exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring
    rw [h5, h4]
    ring
  · have h4 : (Fintype.card ι : ℝ) = ∑ v, x v := by
      rw [← sum_fiberwise univ row x]
      simp [h1]
    have h5 := sum_alternating (K := K) fun v => negMulLog (x v) + x v
    rw [mul_one, h4, sub_eq_sub_iff_add_eq_add, ← sum_add_distrib, ← h5, bethe, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    rw [cell, sum_add_distrib]
    ring

/-! ### The bound -/

/-- A conflict: an edge between different rows. -/
def Conf (K : SimpleGraph V) (row : V → ι) (u v : V) : Prop := K.Adj u v ∧ row u ≠ row v

/-- The weight of the conflicts of `u` with row `r`. -/
def localLoad (K : SimpleGraph V) (row : V → ι) (x : V → ℝ) (u : V) (r : ι) : ℝ :=
  ∑ w, if Conf K row u w ∧ row w = r then x w else 0

omit [Fintype ι] in
theorem tuples_le (hx : ∀ v, 0 ≤ x v)
    (load : ∀ u, ∑ w, (if Conf K row u w then x w else 0) ≤ 1 / 2) {m : ℕ} (hm : 0 < m) :
    6 * tuples K row x m ≤ ∑ v, ∑ u, if Conf K row v u then x v * x u *
      ((4 - 8 * (1 / 2) ^ m) + 2 * ((1 - localLoad K row x u (row v) - localLoad K row x v (row u)) *
        (4 * m * (1 / 2) ^ m) + (localLoad K row x u (row v) + localLoad K row x v (row u)) *
          (4 - 8 * (1 / 2) ^ m))) else 0 := by
  have h0 : ∀ f : Fin m → V, 0 ≤ ∏ i, x (f i) := fun f => prod_nonneg fun i _ => hx _
  have hloc : ∀ u r, 0 ≤ localLoad K row x u r ∧ localLoad K row x u r ≤ 1 / 2 := fun u r => by
    refine ⟨sum_nonneg fun w _ => ?_, (sum_le_sum fun w _ => ?_).trans (load u)⟩
    · split_ifs
      exacts [hx w, le_rfl]
    · by_cases h : Conf K row u w
      · rw [ite_eq_left h]
        split_ifs
        exacts [le_rfl, hx w]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
  have hload0 : ∀ u, 0 ≤ ∑ w, (if Conf K row u w then x w else 0) := fun u =>
    sum_nonneg fun w _ => by
      split_ifs
      exacts [hx w, le_rfl]
  have step1 : 6 * tuples K row x m ≤
      ∑ I ∈ parts m, (∑ f : Fin m → V,
        (if Multi K row f ∧ Sep (row ∘ f) I then ∏ i, x (f i) else 0)) +
      2 * ∑ I ∈ parts m, ∑ f : Fin m → V,
        (if Multi K row f ∧ Sep (row ∘ f) I ∧ Two (row ∘ f) I then ∏ i, x (f i) else 0) := by
    rw [sum_comm, sum_comm (s := parts m) (t := univ), tuples, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    by_cases hf : Multi K row f
    · have h2 := six_le (row ∘ f) hf.2
      have h3 : (6 : ℝ) ≤ ∑ I ∈ parts m,
          if Sep (row ∘ f) I then (1 + if Two (row ∘ f) I then 2 else 0) else 0 := by
        exact_mod_cast h2
      simp only [hf, true_and, ite_true]
      refine (mul_le_mul_of_nonneg_right h3 (h0 f)).trans (le_of_eq ?_)
      rw [mul_sum, ← sum_add_distrib, sum_mul]
      refine sum_congr rfl fun I _ => ?_
      by_cases h4 : Sep (row ∘ f) I <;> by_cases h5 : Two (row ∘ f) I <;> simp [h4, h5]
      ring
    · simp [hf]
  have step2 : ∀ I ∈ parts m, ∑ f : Fin m → V,
      (if Multi K row f ∧ Sep (row ∘ f) I then ∏ i, x (f i) else 0) ≤
        ∑ v, ∑ u, if Conf K row v u then x v * x u *
          ((∑ w, if Conf K row u w then x w else 0) ^ (#I - 1) *
            (∑ w, if Conf K row v w then x w else 0) ^ (#Iᶜ - 1)) else 0 := by
    intro I hI
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_filter.mp hI).2
    rw [mem_compl] at hb
    refine split_le hx (Conf K row) (fun u _ w => Conf K row u w)
      (fun f => Multi K row f ∧ Sep (row ∘ f) I) ha hb fun f hf => ?_
    have h2 : ∀ i j, row (f i) ≠ row (f j) → Conf K row (f i) (f j) := fun i j h =>
      ⟨hf.1.1 i j fun h' => h (congrArg row h'), h⟩
    exact ⟨h2 a b (hf.2 a ha b hb), fun i hi => h2 b i (hf.2 i hi b hb).symm,
      fun i hi => h2 a i (hf.2 a ha i hi)⟩
  have step3 : ∀ I ∈ parts m, ∑ f : Fin m → V,
      (if Multi K row f ∧ Sep (row ∘ f) I ∧ Two (row ∘ f) I then ∏ i, x (f i) else 0) ≤
        ∑ v, ∑ u, if Conf K row v u then x v * x u *
          (localLoad K row x u (row v) ^ (#I - 1) *
            localLoad K row x v (row u) ^ (#Iᶜ - 1)) else 0 := by
    intro I hI
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_filter.mp hI).2
    rw [mem_compl] at hb
    refine split_le hx (Conf K row) (fun u v w => Conf K row u w ∧ row w = row v)
      (fun f => Multi K row f ∧ Sep (row ∘ f) I ∧ Two (row ∘ f) I) ha hb fun f hf => ?_
    have h2 : ∀ i j, row (f i) ≠ row (f j) → Conf K row (f i) (f j) := fun i j h =>
      ⟨hf.1.1 i j fun h' => h (congrArg row h'), h⟩
    exact ⟨h2 a b (hf.2.1 a ha b hb),
      fun i hi => ⟨h2 b i (hf.2.1 i hi b hb).symm, hf.2.2.1 i hi a ha⟩,
      fun i hi => ⟨h2 a i (hf.2.1 a ha i hi), hf.2.2.2 i hi b hb⟩⟩
  have collect : ∀ g h : V → V → ℝ, ∑ I ∈ parts m, (∑ v, ∑ u, if Conf K row v u then x v * x u *
      (g u v ^ (#I - 1) * h v u ^ (#Iᶜ - 1)) else 0) =
        ∑ v, ∑ u, if Conf K row v u then x v * x u * splitSum m (g u v) (h v u) else 0 := by
    intro g h
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [splitSum, mul_sum]
    · exact sum_const_zero
  have a1 := sum_le_sum step2
  have a2 := sum_le_sum step3
  rw [collect (fun u _ => ∑ w, if Conf K row u w then x w else 0)
    fun v _ => ∑ w, if Conf K row v w then x w else 0] at a1
  rw [collect (fun u v => localLoad K row x u (row v)) fun v u => localLoad K row x v (row u)] at a2
  refine step1.trans ((add_le_add a1 (mul_le_mul_of_nonneg_left a2 zero_le_two)).trans ?_)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  split_ifs
  · have h3 := splitSum_le hm (hload0 u) (load u) (hload0 v) (load v)
    have h4 := splitSum_le_mean hm (hloc u (row v)).1 (hloc u (row v)).2 (hloc v (row u)).1
      (hloc v (row u)).2
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left h4 zero_le_two))
      (mul_nonneg (hx v) (hx u))
    linarith
  · simp

/-- The entropies of the rows exceed `bethe K x` by at most the weight of the conflicts. -/
theorem entropy_sub_bethe_le (hrow : ∀ u v, u ≠ v → row u = row v → K.Adj u v)
    (h1 : ∀ r, ∑ v with row v = r, x v = 1) (hx : Poly K x)
    (load : ∀ u, ∑ w, (if Conf K row u w then x w else 0) ≤ 1 / 2) :
    ∑ v, negMulLog (x v) - bethe K x ≤
      (∑ v, ∑ u, if Conf K row v u then x v * x u * (4 / 3 * (1 + localLoad K row x v (row u)))
        else 0) * log 2 := by
  have h2 := (hasSum_bethe hrow h1 hx).mul_left 6
  let a : V → V → ℝ := fun v u => localLoad K row x u (row v) + localLoad K row x v (row u)
  have h3 : HasSum (fun k => ∑ v, ∑ u, if Conf K row v u then x v * x u *
      (coeff k * (4 - 8 * (1 / 2) ^ (k + 2)) + 2 * ((1 - a v u) *
        (coeff k * (4 * (k + 2 : ℕ) * (1 / 2) ^ (k + 2))) + a v u *
          (coeff k * (4 - 8 * (1 / 2) ^ (k + 2))))) else 0)
      (∑ v, ∑ u, if Conf K row v u then x v * x u *
        (4 * log 2 + 2 * ((1 - a v u) * (2 * log 2) + a v u * (4 * log 2))) else 0) := by
    refine hasSum_sum fun v _ => hasSum_sum fun u _ => ?_
    split_ifs
    · exact (hasSum_all.add (((hasSum_one.mul_left _).add (hasSum_all.mul_left _)).mul_left 2)).mul_left _
    · exact hasSum_zero
  have h4 := hasSum_le (fun k => ?_) h2 h3
  · have h5 : ∑ v, ∑ u, (if Conf K row v u then x v * x u * localLoad K row x u (row v) else 0) =
        ∑ v, ∑ u, if Conf K row v u then x v * x u * localLoad K row x v (row u) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      refine if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ ?_ rfl
      ring
    set X := ∑ v, ∑ u, (if Conf K row v u then x v * x u else 0)
    set Y := ∑ v, ∑ u, (if Conf K row v u then x v * x u * localLoad K row x v (row u) else 0)
    set Y' := ∑ v, ∑ u, (if Conf K row v u then x v * x u * localLoad K row x u (row v) else 0)
    have h6 : (∑ v, ∑ u, if Conf K row v u then x v * x u *
        (4 * log 2 + 2 * ((1 - a v u) * (2 * log 2) + a v u * (4 * log 2))) else 0) =
          (8 * X + 4 * Y + 4 * Y') * log 2 := by
      simp only [X, Y, Y', mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      split_ifs
      · simp only [a]; ring
      · ring
    have h7 : (∑ v, ∑ u, if Conf K row v u then
        x v * x u * (4 / 3 * (1 + localLoad K row x v (row u))) else 0) = 4 / 3 * X + 4 / 3 * Y := by
      simp only [X, Y, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [h6, h5] at h4
    rw [h7]
    linarith
  · have h5 := mul_le_mul_of_nonneg_left (tuples_le hx.1 load (m := k + 2) (by omega))
      (coeff_nonneg k)
    have h6 : 6 * (coeff k * tuples K row x (k + 2)) = coeff k * (6 * tuples K row x (k + 2)) := by
      ring
    rw [h6]
    refine h5.trans (le_of_eq ?_)
    simp only [mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    split_ifs
    · simp only [a]; ring
    · ring

end PerfectRows
