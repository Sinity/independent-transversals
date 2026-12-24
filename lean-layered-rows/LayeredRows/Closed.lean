module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LayeredRows.Order

/-!
# The closed form

If `e + f ≤ k < 2`, then `rowGain e f` is at least the affine function with the same values at
`(0, 0)`, `(k, 0)` and `(0, k)`. This gives a bound that depends only on the sums of all `e i` and
all `f i`.
-/

@[expose] public noncomputable section
open Finset Real
open UnusedClasses (transversals)
open scoped Classical
namespace LayeredRows

theorem log_chord {u v s : ℝ} (hu : 0 < u) (hv : 0 < v) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    s * log u + (1 - s) * log v ≤ log (s * u + (1 - s) * v) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hv) s0
    (sub_nonneg.mpr s1) (by ring)
  simpa only [smul_eq_mul] using h

/-- The mean of four values, with product weights. -/
theorem log_four {a b c d s t x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hx : x = s * (t * a + (1 - t) * b) + (1 - s) * (t * c + (1 - t) * d)) :
    s * (t * log a + (1 - t) * log b) + (1 - s) * (t * log c + (1 - t) * log d) ≤ log x := by
  have mix : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < t * u + (1 - t) * v := fun {u v} hu hv => by
    rcases t0.eq_or_lt with h | h
    · rw [← h]; linarith
    · linarith [mul_pos h hu, mul_nonneg (sub_nonneg.mpr t1) hv.le]
  rw [hx]
  refine le_trans ?_ (log_chord (mix ha hb) (mix hc hd) s0 s1)
  exact add_le_add (mul_le_mul_of_nonneg_left (log_chord ha hb t0 t1) s0)
    (mul_le_mul_of_nonneg_left (log_chord hc hd t0 t1) (sub_nonneg.mpr s1))

/-- The corner `(k - 1, 1)`, with `u = k - 1`. -/
theorem corner {u : ℝ} (u0 : 0 ≤ u) (u1 : u < 1) :
    0 ≤ (2 + 3 * u) * log (2 - u) + (1 - 3 * u) * log (1 - u) - 2 * log 2 := by
  have hA := hasSum_pow_div_log_of_abs_lt_one (x := u / 2) (by rw [abs_lt]; constructor <;> linarith)
  have hB := hasSum_pow_div_log_of_abs_lt_one (x := u) (by rw [abs_lt]; constructor <;> linarith)
  set A := -log (1 - u / 2) with hAdef
  set B := -log (1 - u) with hBdef
  have hA' := (hasSum_nat_add_iff' 1).mpr hA
  have hB' := (hasSum_nat_add_iff' 1).mpr hB
  have h := ((hB.sub hA).mul_left (3 * u)).sub ((hA'.mul_left 2).add hB')
  have h0 := h.nonneg fun n => by
    have n1 : (0 : ℝ) < n + 1 := by positivity
    have n2 : (0 : ℝ) < n + 2 := by positivity
    have q1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.le_add_left 1 n)
      simpa using this
    have key : (1 + (1 / 2 : ℝ) ^ (n + 1)) / (n + 2) ≤ 3 * (1 - (1 / 2) ^ (n + 1)) / (n + 1) := by
      rw [div_le_div_iff₀ n2 n1]
      refine mul_le_mul ?_ (by linarith) n1.le (by linarith)
      linarith
    have e : ∀ m : ℕ, (u / 2) ^ m = u ^ m * (1 / 2) ^ m := fun m => by
      rw [← mul_pow, mul_one_div]
    have k2 := mul_nonneg (pow_nonneg u0 (n + 2)) (sub_nonneg.mpr key)
    refine k2.trans (le_of_eq ?_)
    rw [e, e]
    push_cast
    have n3 : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [n3]
    field_simp
    ring
  simp only [range_one, sum_singleton, pow_one, zero_add, Nat.cast_zero, div_one] at h0
  have e : log (2 - u) = log 2 + log (1 - u / 2) := by
    rw [← log_mul two_ne_zero (by linarith)]
    congr 1
    ring
  have l2 := log_two_gt_d9
  norm_num at l2
  have h2 := mul_nonneg u0 (by linarith : 0 ≤ 3 * log 2 - 2)
  have eA : log (1 - u / 2) = -A := by rw [hAdef, neg_neg]
  have eB : log (1 - u) = -B := by rw [hBdef, neg_neg]
  rw [e, eA, eB]
  linarith

/-- **The affine lower bound for a row.** -/
theorem rowGain_ge {e f k : ℝ} (k0 : 0 < k) (k2 : k < 2) (e0 : 0 ≤ e) (f0 : 0 ≤ f)
    (hk : e + f ≤ k) :
    log 2 - e / k * (log 2 - log (2 - k)) - f / k * (log 2 - rowGain 0 k) ≤ rowGain e f := by
  have k0' := k0.ne'
  rcases le_or_gt k 1 with k1 | k1
  · -- the first formula holds everywhere
    have f1 : f ≤ 1 := by linarith
    rw [rowGain, ite_eq_left k1, rowGain, ite_eq_left f1, sub_zero]
    have h1 := log_chord (u := 2 - k) (v := 2) (s := e / k) (by linarith) two_pos (by positivity)
      ((div_le_one k0).mpr (by linarith))
    have h2 := log_chord (u := 2 - k) (v := 2) (s := (e + f) / k) (by linarith) two_pos
      (by positivity) ((div_le_one k0).mpr hk)
    rw [show e / k * (2 - k) + (1 - e / k) * 2 = 2 - e by field_simp; ring] at h1
    rw [show (e + f) / k * (2 - k) + (1 - (e + f) / k) * 2 = 2 - e - f by field_simp; ring,
      add_div] at h2
    linarith
  have hg : rowGain 0 k = (log 2 + log (2 - k)) / 3 + log (3 - k) / 6 := by
    rw [rowGain, ite_eq_right (not_le.mpr k1), sub_zero, sub_zero, sub_zero, one_mul,
      log_mul two_ne_zero (by linarith)]
  set g := rowGain 0 k with hgdef
  have l2 := log_two_lt_d9
  norm_num at l2
  -- the corner `(0, 1)`
  have c1 : g ≤ (1 - k / 2) * log 2 := by
    have h1 := log_le_sub_one_of_pos (x := 2 - k) (by linarith)
    have h2 := log_le_sub_one_of_pos (x := (3 - k) / 2) (by linarith)
    rw [log_div (by linarith) two_ne_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left l2.le (by linarith : 0 ≤ k - 1)
    rw [hg]
    linarith
  -- the corner `(k - 1, 1)`
  have c2 : k * (log 2 - (log (3 - k) + log (2 - k)) / 2) ≤
      (k - 1) * (log 2 - log (2 - k)) + (log 2 - g) := by
    have h := corner (u := k - 1) (by linarith) (by linarith)
    rw [show 2 - (k - 1) = 3 - k by ring, show 1 - (k - 1) = 2 - k by ring] at h
    rw [hg]
    linarith
  have c1' : log 2 - 1 / k * (log 2 - g) ≤ log 2 / 2 := by
    have : log 2 / 2 ≤ 1 / k * (log 2 - g) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ k0]
      linarith
    linarith
  have c2' : log 2 - (k - 1) / k * (log 2 - log (2 - k)) - 1 / k * (log 2 - g) ≤
      (log (3 - k) + log (2 - k)) / 2 := by
    have : log 2 - (log (3 - k) + log (2 - k)) / 2 ≤
        ((k - 1) * (log 2 - log (2 - k)) + (log 2 - g)) / k := by
      rw [le_div_iff₀ k0]
      linarith
    rw [add_div _ _ k] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
    linarith
  rcases le_or_gt f 1 with f1 | f1
  · -- four corners
    have kf : 0 < k - f := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = e / (k - f) := ⟨_, rfl⟩
    have s0 : 0 ≤ s := hs ▸ by positivity
    have s1 : s ≤ 1 := hs ▸ (div_le_one kf).mpr (by linarith)
    have he : e = s * (k - f) := by rw [hs]; field_simp
    have h1 := log_four (a := 3 - k) (b := 2 - k) (c := 2) (d := 2) (s := s) (t := f) (x := 2 - e)
      (by linarith) (by linarith) two_pos two_pos s0 s1 f0 f1 (by rw [he]; ring)
    have h2 := log_four (a := 2 - k) (b := 2 - k) (c := 1) (d := 2) (s := s) (t := f)
      (x := 2 - e - f) (by linarith) (by linarith) one_pos two_pos s0 s1 f0 f1 (by rw [he]; ring)
    rw [log_one] at h2
    have w1 := mul_le_mul_of_nonneg_left c1' (mul_nonneg (sub_nonneg.mpr s1) f0)
    have w2 := mul_le_mul_of_nonneg_left c2' (mul_nonneg s0 f0)
    have split : log 2 - e / k * (log 2 - log (2 - k)) - f / k * (log 2 - g) =
        (1 - s) * f * (log 2 - 1 / k * (log 2 - g)) +
        s * f * (log 2 - (k - 1) / k * (log 2 - log (2 - k)) - 1 / k * (log 2 - g)) +
        (1 - s) * (1 - f) * log 2 + s * (1 - f) * log (2 - k) := by
      rw [he]
      field_simp
      ring
    rw [split, rowGain, ite_eq_left f1]
    linarith
  · -- three corners
    have fk : f ≤ k := by linarith
    have k1' : 0 < k - 1 := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = (f - 1) / (k - 1) := ⟨_, rfl⟩
    have t0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) k1'.le
    have t1 : t ≤ 1 := ht ▸ (div_le_one k1').mpr (by linarith)
    have hf : f = 1 + t * (k - 1) := by rw [ht]; field_simp; ring
    obtain ⟨s, s0, s1, he⟩ : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ e = s * ((1 - t) * (k - 1)) := by
      have hkf : k - f = (1 - t) * (k - 1) := by rw [hf]; ring
      rw [← hkf]
      rcases fk.eq_or_lt with h | h
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
      · have : 0 < k - f := by linarith
        exact ⟨e / (k - f), by positivity, (div_le_one this).mpr (by linarith), by field_simp⟩
    have h1 := log_four (a := 2) (b := 2) (c := 3 - k) (d := 2) (s := t) (t := s) (x := 2 - e)
      two_pos two_pos (by linarith) two_pos t0 t1 s0 s1 (by rw [he]; ring)
    have h2 := log_four (a := 2 - k) (b := 2 - k) (c := 2 - k) (d := 1) (s := t) (t := s)
      (x := 2 - e - f) (by linarith) (by linarith) (by linarith) one_pos t0 t1 s0 s1
      (by rw [he, hf]; ring)
    have h3 := log_four (a := 1) (b := 1) (c := 2 - k) (d := 1) (s := t) (t := s) (x := 1 - e)
      one_pos one_pos (by linarith) one_pos t0 t1 s0 s1 (by rw [he]; ring)
    have h4 := log_four (a := 3 - k) (b := 3 - k) (c := 3 - k) (d := 2) (s := t) (t := s)
      (x := 3 - e - f) (by linarith) (by linarith) (by linarith) two_pos t0 t1 s0 s1
      (by rw [he, hf]; ring)
    rw [log_one] at h2 h3
    have w1 := mul_le_mul_of_nonneg_left c1' (mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr s1))
    have w2 := mul_le_mul_of_nonneg_left c2' (mul_nonneg (sub_nonneg.mpr t1) s0)
    have split : log 2 - e / k * (log 2 - log (2 - k)) - f / k * (log 2 - g) =
        (1 - t) * (1 - s) * (log 2 - 1 / k * (log 2 - g)) +
        (1 - t) * s * (log 2 - (k - 1) / k * (log 2 - log (2 - k)) - 1 / k * (log 2 - g)) +
        t * g := by
      rw [he, hf]
      field_simp
      ring
    rw [split, rowGain, ite_eq_right (not_le.mpr f1), log_mul (by linarith) (by linarith),
      log_mul (by linarith) (by linarith)]
    have tg : t * g = t * ((log 2 + log (2 - k)) / 3 + log (3 - k) / 6) := by rw [hg]
    rw [tg]
    linarith

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- **The closed form.** -/
theorem layers_closed (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (size : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (layer : R → ℕ) {e f : R → ℝ} (he : ∀ i, ∑ j with layer j < layer i, D j i = e i)
    (hf : ∀ i, ∑ j with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i j, j ≠ i → layer j = layer i → D j i ≤ 1) {k : ℝ} (k0 : 0 < k) (k2 : k < 2)
    (hk : ∀ i, e i + f i ≤ k) :
    (2 * d : ℝ) ^ Fintype.card R * ((2 - k) / 2) ^ ((∑ i, e i) / k) *
      (exp (rowGain 0 k) / 2) ^ ((∑ i, f i) / k) ≤ #(transversals G) := by
  refine le_trans ?_ (layers G size nonneg links layer he hf le_one fun i => (hk i).trans_lt k2)
  have h1 : (Fintype.card R : ℝ) * log 2 - (∑ i, e i) / k * (log 2 - log (2 - k)) -
      (∑ i, f i) / k * (log 2 - rowGain 0 k) ≤ ∑ i, rowGain (e i) (f i) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => rowGain_ge k0 k2
      (he i ▸ sum_nonneg fun j _ => nonneg j i) (hf i ▸ sum_nonneg fun j _ => nonneg j i) (hk i))
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul,
      ← sum_mul, ← sum_div, ← sum_div]
  have e1 : (2 : ℝ) ^ Fintype.card R = exp (Fintype.card R * log 2) := by
    rw [← log_pow, exp_log (by positivity)]
  have h2 : 0 < 2 - k := by linarith
  rw [mul_pow, rpow_def_of_pos (div_pos h2 two_pos), rpow_def_of_pos (div_pos (exp_pos _) two_pos),
    log_div h2.ne' two_ne_zero, log_div (exp_pos _).ne' two_ne_zero, log_exp, e1]
  calc _ = (d : ℝ) ^ Fintype.card R * exp ((Fintype.card R : ℝ) * log 2 -
        (∑ i, e i) / k * (log 2 - log (2 - k)) - (∑ i, f i) / k * (log 2 - rowGain 0 k)) := by
        rw [show (Fintype.card R : ℝ) * log 2 - (∑ i, e i) / k * (log 2 - log (2 - k)) -
          (∑ i, f i) / k * (log 2 - rowGain 0 k) = Fintype.card R * log 2 +
            (log (2 - k) - log 2) * ((∑ i, e i) / k) +
              (rowGain 0 k - log 2) * ((∑ i, f i) / k) by ring, exp_add, exp_add]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) (by positivity)

end LayeredRows
