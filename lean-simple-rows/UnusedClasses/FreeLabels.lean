module

public import UnusedClasses.Weighted
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Labels without conflicts

In every row the labels without conflicts have weight at least `1 / 4`, and every label has
conflicts of weight at most `1 / 2`. Then a random choice is free of conflicts with probability at
least `(3 / 5) ^ n` (`pow_le_mean_free`).

`weighted w t b S` is the mean of `free t S` with additional factors `b` for the labels. Suppose
that the labels `v` of the rows in `S` get the new factor `1 - t u v`, for a fixed label `u`. This
is done in one row after another. The labels without conflicts keep their factors, so the loss in
each row is limited: the total loss is at most a factor `exp (-2)` for all `b`
(`exp_mul_weighted_le`), and with this, at most `exp (-3 s)` for `b = 1`, where `s` is the weight of
the conflicts of `u` in `S` (`exp_mul_mean_le`). Now add the rows one by one, in the given order and
in the reverse order. Every conflict is counted in one of the two orders.
-/

@[expose] public noncomputable section
open Finset NestedHalves
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {S T : Finset R}

/-- Factors in `[0, 1]`, equal to `1` for the labels without conflicts. -/
structure Factors (t : (Σ r, L r) → (Σ r, L r) → ℝ) (b : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ b v
  le_one : ∀ v, b v ≤ 1
  clear : ∀ v, (∀ u, t v u = 0) → b v = 1

omit [LinearOrder R] in
theorem Factors.mul {b : (Σ r, L r) → ℝ} (hb : Factors t b) (ht : Fractional w t) (u : Σ r, L r) :
    Factors t fun v => b v * (1 - t u v) where
  nonneg v := mul_nonneg (hb.nonneg v) (sub_nonneg.mpr (ht.le_one u v))
  le_one v := (mul_le_of_le_one_right (hb.nonneg v) (sub_le_self _ (ht.nonneg u v))).trans
    (hb.le_one v)
  clear v hv := by rw [hb.clear v hv, ht.symm, hv, sub_zero, one_mul]

/-- The factors `1 - t u v` for the labels `v` of the rows in `T`. -/
theorem Factors.on_rows {b : (Σ r, L r) → ℝ} (hb : Factors t b) (ht : Fractional w t)
    (u : Σ r, L r) (T : Finset R) :
    Factors t fun v => b v * if v.1 ∈ T then 1 - t u v else 1 where
  nonneg v := mul_nonneg (hb.nonneg v) (by
    split_ifs
    exacts [sub_nonneg.mpr (ht.le_one u v), zero_le_one])
  le_one v := by
    split_ifs
    · exact (hb.mul ht u).le_one v
    · rw [mul_one]
      exact hb.le_one v
  clear v hv := by rw [hb.clear v hv, ht.symm, hv, sub_zero, ite_self, one_mul]

section
variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t)
include h0 ht

theorem weighted_mul_le {b : (Σ r, L r) → ℝ} (hb : Factors t b) (u : Σ r, L r) :
    weighted w t (fun v => b v * (1 - t u v)) S ≤ weighted w t b S :=
  mean_mono h0 fun x => mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => (hb.mul ht u).nonneg _) fun _ _ =>
      mul_le_of_le_one_right (hb.nonneg _) (sub_le_self _ (ht.nonneg _ _)))
    (free_nonneg ht S x)

variable (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1)
  (clear : ∀ r, 1 / 4 ≤ ∑ a with ∀ v, t ⟨r, a⟩ v = 0, w ⟨r, a⟩)
include h1 clear

/-- One row gets the new factors. -/
theorem exp_mul_weighted_insert_le {κ k : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (num : ∀ s, 0 ≤ s → s ≤ 1 / 2 → s ≤ (Real.exp (k * s) - 1) * (1 / 4 + κ * (3 / 4 - s)))
    {b : (Σ r, L r) → ℝ} (hb : Factors t b) (u : Σ r, L r) {j : R} (hj : j ∉ S)
    (low : ∀ a, κ * weighted w t b S ≤
      b ⟨j, a⟩ * weighted w t (fun v => b v * (1 - t ⟨j, a⟩ v)) S) :
    Real.exp (-(k * load w t u j)) * weighted w t b (insert j S) ≤
      weighted w t (fun v => b v * if v.1 = j then 1 - t u v else 1) (insert j S) := by
  set K := weighted w t b S
  have hK : 0 ≤ K := weighted_nonneg h0 ht hb.nonneg
  let X (a : L j) : ℝ := b ⟨j, a⟩ * weighted w t (fun v => b v * (1 - t ⟨j, a⟩ v)) S
  have hX (a) : X a ≤ K := (mul_le_of_le_one_left (weighted_nonneg h0 ht (hb.mul ht _).nonneg)
    (hb.le_one _)).trans (weighted_mul_le h0 ht hb _)
  have hX' (a) (ha : ∀ v, t ⟨j, a⟩ v = 0) : X a = K := by
    simp only [X, ha, sub_zero, mul_one, hb.clear _ ha, one_mul, K]
  have e1 : weighted w t b (insert j S) = ∑ a, w ⟨j, a⟩ * X a := weighted_insert h1 ht b hj
  have e2 : weighted w t (fun v => b v * if v.1 = j then 1 - t u v else 1) (insert j S) =
      ∑ a, w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) * X a := by
    rw [weighted_insert h1 ht _ hj]
    refine sum_congr rfl fun a _ => ?_
    rw [weighted_congr (b' := fun v => b v * (1 - t ⟨j, a⟩ v)) fun v hv => by
      rw [ite_eq_right (ne_of_mem_of_not_mem hv hj), mul_one]]
    simp only [ite_true, X]
    ring
  set s := load w t u j
  have hs : 0 ≤ s := load_nonneg h0 ht u j
  have hs' : s ≤ 1 / 2 := load_le h0 ht u j
  set φ := ∑ a with ∀ v, t ⟨j, a⟩ v = 0, w ⟨j, a⟩
  have hφ : 1 / 4 ≤ φ := clear j
  -- the loss
  have loss : (∑ a, w ⟨j, a⟩ * X a) - ∑ a, w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) * X a ≤ s * K := by
    rw [← sum_sub_distrib]
    change _ ≤ (∑ a, w ⟨j, a⟩ * t u ⟨j, a⟩) * K
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (hX a) (mul_nonneg (h0 ⟨j, a⟩) (ht.nonneg u ⟨j, a⟩))
    linarith
  -- what remains
  have rest : (1 / 4 + κ * (3 / 4 - s)) * K ≤ ∑ a, w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) * X a := by
    have h2 : ∑ a, w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) = 1 - s := by
      simp only [mul_sub, mul_one, sum_sub_distrib, h1]
      rfl
    have h3 (a) : w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) * (κ * K) +
        (if ∀ v, t ⟨j, a⟩ v = 0 then w ⟨j, a⟩ else 0) * ((1 - κ) * K) ≤
          w ⟨j, a⟩ * (1 - t u ⟨j, a⟩) * X a := by
      split_ifs with ha
      · rw [hX' a ha, ht.symm u, ha]
        linarith
      · rw [zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (low a)
          (mul_nonneg (h0 _) (sub_nonneg.mpr (ht.le_one _ _)))
    have h4 := sum_le_sum fun a (_ : a ∈ univ) => h3 a
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, h2, ← sum_filter] at h4
    refine le_trans ?_ h4
    have := mul_le_mul_of_nonneg_right hφ (mul_nonneg (sub_nonneg.mpr hκ1) hK)
    linarith
  rw [e1, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have he : 0 ≤ Real.exp (k * s) - 1 := by
    have h5 := num s hs hs'
    by_contra! h6
    have h7 : 0 < 1 / 4 + κ * (3 / 4 - s) := by
      have := mul_nonneg hκ (by linarith : (0 : ℝ) ≤ 3 / 4 - s)
      linarith
    linarith [mul_neg_of_neg_of_pos h6 h7]
  have h8 := mul_le_mul_of_nonneg_right (num s hs hs') hK
  have h9 := mul_le_mul_of_nonneg_left rest he
  linarith

/-- One row after another gets the new factors. -/
theorem exp_mul_weighted_partial_le {κ k : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (num : ∀ s, 0 ≤ s → s ≤ 1 / 2 → s ≤ (Real.exp (k * s) - 1) * (1 / 4 + κ * (3 / 4 - s)))
    {b : (Σ r, L r) → ℝ} (hb : Factors t b) (u : Σ r, L r)
    (low : ∀ b', Factors t b' → ∀ j ∈ S, (∀ a, b' ⟨j, a⟩ = b ⟨j, a⟩) → ∀ a,
      κ * weighted w t b' (S.erase j) ≤
        b' ⟨j, a⟩ * weighted w t (fun v => b' v * (1 - t ⟨j, a⟩ v)) (S.erase j)) (hT : T ⊆ S) :
    Real.exp (-(k * ∑ j ∈ T, load w t u j)) * weighted w t b S ≤
      weighted w t (fun v => b v * if v.1 ∈ T then 1 - t u v else 1) S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [insert_subset_iff] at hT
    have hb' := hb.on_rows ht u T
    have h2 := exp_mul_weighted_insert_le h0 ht h1 clear hκ hκ1 num hb' u (notMem_erase j S)
      (low _ hb' j hT.1 fun a => by simp [hj])
    rw [insert_erase hT.1] at h2
    rw [sum_insert hj, mul_add, neg_add, Real.exp_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hT.2) (Real.exp_pos _).le).trans (h2.trans_eq ?_)
    refine weighted_congr fun v _ => ?_
    by_cases hv : v.1 = j
    · simp [hv, hj]
    · simp [hv]

/-- The first bound, for all factors `b`. -/
theorem exp_mul_weighted_le {b : (Σ r, L r) → ℝ} (hb : Factors t b) (u : Σ r, L r) :
    1 / 8 * weighted w t b S ≤ weighted w t (fun v => b v * (1 - t u v)) S := by
  have h := exp_mul_weighted_partial_le (κ := 0) (k := 4) h0 ht h1 clear le_rfl zero_le_one
    (fun s _ _ => by linarith [Real.add_one_le_exp (4 * s)]) hb u (fun b' hb' j _ _ a => by
      rw [zero_mul]
      exact mul_nonneg (hb'.nonneg _) (weighted_nonneg h0 ht (hb'.mul ht _).nonneg)) (Subset.refl S)
  rw [weighted_congr (b := fun v => b v * if v.1 ∈ S then 1 - t u v else 1)
    (b' := fun v => b v * (1 - t u v)) fun v hv => by rw [ite_eq_left hv]] at h
  refine (mul_le_mul_of_nonneg_right ?_ (weighted_nonneg h0 ht hb.nonneg)).trans h
  have h2 : Real.exp (-2) ≤ Real.exp (-(4 * ∑ j ∈ S, load w t u j)) :=
    Real.exp_le_exp.mpr (by linarith [sum_load_le h0 ht u S])
  refine le_trans ?_ h2
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos 2) ?_
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

/-- The second bound, for `b = 1`. -/
theorem exp_mul_mean_le (u : Σ r, L r) :
    Real.exp (-(3 * ∑ j ∈ S, load w t u j)) * weighted w t (fun _ => 1) S ≤
      weighted w t (fun v => 1 - t u v) S := by
  have hb : Factors t fun _ => 1 := ⟨fun _ => zero_le_one, fun _ => le_rfl, fun _ _ => rfl⟩
  have h := exp_mul_weighted_partial_le (κ := 1 / 8) (k := 3) h0 ht h1 clear (by norm_num)
    (by norm_num) (fun s hs hs' => ?_) hb u (fun b' hb' j _ e a => ?_) (Subset.refl S)
  · rwa [weighted_congr (b := fun v => 1 * if v.1 ∈ S then 1 - t u v else 1)
      (b' := fun v => 1 - t u v) fun v hv => by rw [ite_eq_left hv, one_mul]] at h
  · have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * s by linarith)
    have h3 : 3 * s + (3 * s) ^ 2 / 2 ≤ Real.exp (3 * s) - 1 := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by linarith))
    nlinarith [mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) (sub_nonneg.mpr hs')]
  · rw [e, one_mul]
    exact exp_mul_weighted_le h0 ht h1 clear hb' _

/-- The factor for the row `i`, if the rows in `S` come before it. -/
def gain (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i : R) (S : Finset R) : ℝ :=
  ∑ a, w ⟨i, a⟩ * Real.exp (-(3 * ∑ j ∈ S, load w t ⟨i, a⟩ j))

theorem gain_mul_le {i : R} (hi : i ∉ S) :
    gain w t i S * weighted w t (fun _ => 1) S ≤ weighted w t (fun _ => 1) (insert i S) := by
  rw [weighted_insert h1 ht _ hi, gain, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_assoc]
  simpa using mul_le_mul_of_nonneg_left (exp_mul_mean_le h0 ht h1 clear (S := S) ⟨i, a⟩)
    (h0 ⟨i, a⟩)

omit ht h1 clear [Fintype R] [LinearOrder R] in
theorem gain_nonneg (i : R) (S : Finset R) : 0 ≤ gain w t i S :=
  sum_nonneg fun _ _ => mul_nonneg (h0 _) (Real.exp_pos _).le

theorem prod_gain_lt_le (S : Finset R) :
    ∏ i ∈ S, gain w t i {j ∈ S | j < i} ≤ weighted w t (fun _ => 1) S := by
  induction S using Finset.induction_on_max with
  | empty => simp [weighted_empty h1]
  | insert i S hi ih =>
    have hi' : i ∉ S := fun h => (hi i h).false
    have e1 : ({j ∈ insert i S | j < i} : Finset R) = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl i), filter_true_of_mem hi]
    have e2 : ∏ k ∈ S, gain w t k {j ∈ insert i S | j < k} =
        ∏ k ∈ S, gain w t k {j ∈ S | j < k} :=
      prod_congr rfl fun k hk => by rw [filter_insert, ite_eq_right (hi k hk).not_gt]
    rw [prod_insert hi', e1, e2]
    exact (mul_le_mul_of_nonneg_left ih (gain_nonneg h0 i S)).trans
      (gain_mul_le h0 ht h1 clear hi')

theorem prod_gain_gt_le (S : Finset R) :
    ∏ i ∈ S, gain w t i {j ∈ S | i < j} ≤ weighted w t (fun _ => 1) S := by
  induction S using Finset.induction_on_min with
  | empty => simp [weighted_empty h1]
  | insert i S hi ih =>
    have hi' : i ∉ S := fun h => (hi i h).false
    have e1 : ({j ∈ insert i S | i < j} : Finset R) = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl i), filter_true_of_mem hi]
    have e2 : ∏ k ∈ S, gain w t k {j ∈ insert i S | k < j} =
        ∏ k ∈ S, gain w t k {j ∈ S | k < j} :=
      prod_congr rfl fun k hk => by rw [filter_insert, ite_eq_right (hi k hk).not_gt]
    rw [prod_insert hi', e1, e2]
    exact (mul_le_mul_of_nonneg_left ih (gain_nonneg h0 i S)).trans
      (gain_mul_le h0 ht h1 clear hi')

/-- The two orders together, by the Cauchy-Schwarz inequality. -/
theorem gain_mul_gain (i : R) :
    (3 / 5 : ℝ) ^ 2 ≤ gain w t i {j | j < i} * gain w t i {j | i < j} := by
  let lo (a : L i) := ∑ j with j < i, load w t ⟨i, a⟩ j
  let hi (a : L i) := ∑ j with i < j, load w t ⟨i, a⟩ j
  have h2 (a) : lo a + hi a ≤ 1 / 2 := by
    have hd : Disjoint (univ.filter fun j => j < i) (univ.filter fun j => i < j) :=
      disjoint_filter.mpr fun j _ h => h.not_gt
    change (∑ j with j < i, load w t ⟨i, a⟩ j) + ∑ j with i < j, load w t ⟨i, a⟩ j ≤ _
    rw [← sum_union hd]
    exact sum_load_le h0 ht _ _
  have h3 (a) (ha : ∀ v, t ⟨i, a⟩ v = 0) : lo a + hi a = 0 := by simp [lo, hi, load, ha]
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (L i))
    (r := fun a => w ⟨i, a⟩ * Real.exp (-(3 / 2 * (lo a + hi a))))
    (f := fun a => w ⟨i, a⟩ * Real.exp (-(3 * lo a)))
    (g := fun a => w ⟨i, a⟩ * Real.exp (-(3 * hi a)))
    (fun a _ => mul_nonneg (h0 _) (Real.exp_pos _).le)
    (fun a _ => mul_nonneg (h0 _) (Real.exp_pos _).le) fun a _ => le_of_eq <| by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_mul_mul_comm, ← Real.exp_add, sq (w _)]
      congr 2
      push_cast
      ring
  refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ 2) cs
  have he : 7 / 15 ≤ Real.exp (-(3 / 4)) := by
    have h4 : Real.exp (3 / 4) ≤ 15 / 7 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
      rw [← Real.exp_natCast_mul]
      have h5 : Real.exp ((4 : ℕ) * (3 / 4)) = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h5]
      refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans ?_
      norm_num
    rw [Real.exp_neg]
    refine le_trans (by norm_num) (inv_anti₀ (Real.exp_pos _) h4)
  have each (a) : w ⟨i, a⟩ * (7 / 15) + (if ∀ v, t ⟨i, a⟩ v = 0 then w ⟨i, a⟩ else 0) * (8 / 15) ≤
      w ⟨i, a⟩ * Real.exp (-(3 / 2 * (lo a + hi a))) := by
    split_ifs with ha
    · rw [h3 a ha, mul_zero, neg_zero, Real.exp_zero]
      linarith
    · rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left
        (he.trans (Real.exp_le_exp.mpr (by linarith [h2 a]))) (h0 _)
  have h6 := sum_le_sum fun a (_ : a ∈ univ) => each a
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, h1, ← sum_filter] at h6
  linarith [clear i]

/-- **Labels without conflicts of weight at least `1 / 4` in every row.** -/
theorem pow_le_mean_free : (3 / 5 : ℝ) ^ Fintype.card R ≤ mean w (free t univ) := by
  have e : mean w (free t univ) = weighted w t (fun _ => 1) univ := by simp [weighted]
  have h2 := mul_le_mul (prod_gain_lt_le h0 ht h1 clear univ) (prod_gain_gt_le h0 ht h1 clear univ)
    (prod_nonneg fun _ _ => gain_nonneg h0 _ _)
    (weighted_nonneg h0 ht fun _ => zero_le_one)
  rw [← prod_mul_distrib] at h2
  have h3 := (prod_le_prod₀ (fun _ _ => by positivity) fun i (_ : i ∈ univ) =>
    gain_mul_gain h0 ht h1 clear i).trans h2
  rw [prod_const, card_univ, ← pow_mul, mul_comm 2, pow_mul, ← sq] at h3
  rw [e]
  exact le_of_sq_le_sq h3 (weighted_nonneg h0 ht fun _ => zero_le_one)

end
end UnusedClasses
