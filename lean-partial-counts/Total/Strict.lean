import Activity.RingCompare

/-!
# Strict forms of the polynomial steps

The published steps `ring_poly`, `up_poly` and `three_final` hold with `≤`. For marks of mass one in at
least two rows the inequality is strict. The correction `d` of one more row can be increased a little
without violating the hypotheses.
-/

open Finset NTCoeff Neutral
namespace Total.Row

/-- The correction increases with that of one row less, slowly. -/
lemma perturb {r d d' η : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (hd' : 0 < d') (hη : 0 < η)
    (hrel : d * (1/r + d') = r * d') :
    ∃ d₁, d < d₁ ∧ d₁ ≤ d + η ∧ d₁ * (1/r + (d' + η)) = r * (d' + η) := by
  have hr1 : 1 ≤ 1/r := by rw [le_div_iff₀ hr]; linarith
  have p : 0 < 1/r + d' := by positivity
  have q : 0 < 1/r + (d' + η) := by positivity
  have hrr : r * (1/r) = 1 := by field_simp
  have e : d = r * d' / (1/r + d') := by rw [eq_div_iff p.ne', hrel]
  have e2 : r * (d' + η) / (1/r + (d' + η)) - d = η / ((1/r + d') * (1/r + (d' + η))) := by
    rw [e, div_sub_div _ _ q.ne' p.ne']
    congr 1
    · linear_combination η * hrr
    · ring
  have pq : 1 ≤ (1/r + d') * (1/r + (d' + η)) := by nlinarith
  refine ⟨r * (d' + η) / (1/r + (d' + η)), ?_, ?_, div_mul_cancel₀ _ q.ne'⟩
  · have : 0 < η / ((1/r + d') * (1/r + (d' + η))) := by positivity
    linarith
  · have := div_le_self hη.le pq
    linarith

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}

omit [DecidableEq ι] in
lemma poly_pos {r : ℝ} (hr : 0 < r) (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ A ⊆ s, 0 < W A) :
    0 < poly s u W r := by
  refine sum_pos' (fun B hB ↦ ?_) ⟨∅, empty_mem_powerset _, ?_⟩
  · exact mul_nonneg (prod_nonneg fun i hi ↦ mul_nonneg hr.le (hu i (mem_powerset.mp hB hi)))
      (hw B (mem_powerset.mp hB)).le
  · simpa using hw ∅ (empty_subset _)

lemma split_main {r d' : ℝ} (hm : ∑ i ∈ s, u i = 1) (η : ℝ) :
    ∑ i ∈ s, u i * ((1/r - r + (d' + η) * 1) * W {i} - W ∅) =
      ∑ i ∈ s, u i * ((1/r - r + d') * W {i} - W ∅) + η * ∑ i ∈ s, u i * W {i} := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- `ring_poly` with strict inequality. -/
theorem ring_poly_lt {r d d' : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i = 1) (hw : ∀ A ⊆ s, 0 < W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A)
    (hd0 : 0 < d) (hd0' : 0 < d') (hd2 : d < del r 2) (hrel : d * (1/r + d') = r * d')
    (main : ∑ i ∈ s, u i * ((1/r - r + d') * W {i} - W ∅) <
      2 * ((1+r^2)/r) * del r 2 * coeff s u W 2) :
    ((1-r) + d) * poly s u W r < poly s u W (-(1-r)) := by
  have hc : 0 ≤ ∑ i ∈ s, u i * W {i} :=
    sum_nonneg fun i hi ↦ mul_nonneg (hu i hi) (hw _ (singleton_subset_iff.mpr hi)).le
  set c := ∑ i ∈ s, u i * W {i}
  set gap := 2 * ((1+r^2)/r) * del r 2 * coeff s u W 2 -
    ∑ i ∈ s, u i * ((1/r - r + d') * W {i} - W ∅) with hg
  have gap0 : 0 < gap := sub_pos.mpr main
  set η := min (del r 2 - d) (gap / (c + 1)) with hη
  have η0 : 0 < η := lt_min (sub_pos.mpr hd2) (by positivity)
  obtain ⟨d₁, a1, a2, a3⟩ := perturb hr (by linarith) hd0' η0 hrel
  have b1 : η * c ≤ gap := by
    calc η * c ≤ gap / (c + 1) * (c + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hc (by positivity)
      _ = gap := div_mul_cancel₀ _ (by positivity)
  have h := ring_poly (H := 1) hr h2 hu hm.le (fun A hA ↦ (hw A hA).le) hd zero_le_one le_rfl
    (hd0.trans a1).le (add_pos hd0' η0).le (by linarith [min_le_left (del r 2 - d) (gap / (c+1))])
    a3 (by rw [split_main hm]; linarith)
  rw [hm, sub_self, mul_zero, add_zero, mul_one] at h
  exact (mul_lt_mul_of_pos_right (by linarith) (poly_pos hr hu hw)).trans_le h

/-- `up_poly` with strict inequality. -/
theorem up_poly_lt {r d d' Q δ : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hL : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) (hs : 2 ≤ #s)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i = 1) (hw : ∀ A ⊆ s, 0 < W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ r/(1-r^2) * W A)
    (hd0 : 0 < d) (hd0' : 0 < d') (hdr : d < r) (hrel : d * (1/r + d') = r * d') (hQ : 0 ≤ Q)
    (hδ : 0 < δ) (c2 : 0 < coeff s u W 2)
    (main : ∑ i ∈ s, u i * ((1/r - r + d') * W {i} - W ∅) ≤ Q * coeff s u W 2)
    (num : r*Q + 6/5*r^2*d + δ ≤ 2*((1-r)*((1-r)-r^2))/#s) :
    ((1-r) + d) * poly s u W r < poly s u W (-(1-r)) := by
  have h0 : 0 < r := by linarith
  have hc : 0 ≤ ∑ i ∈ s, u i * W {i} :=
    sum_nonneg fun i hi ↦ mul_nonneg (hu i hi) (hw _ (singleton_subset_iff.mpr hi)).le
  set c := ∑ i ∈ s, u i * W {i}
  set η := min (min δ (r - d)) (δ * coeff s u W 2 / (c + 1)) with hη
  have η0 : 0 < η := lt_min (lt_min hδ (sub_pos.mpr hdr)) (by positivity)
  have e1 : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ r - d := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨d₁, a1, a2, a3⟩ := perturb h0 (by linarith) hd0' η0 hrel
  have b1 : η * c ≤ δ * coeff s u W 2 := by
    calc η * c ≤ δ * coeff s u W 2 / (c + 1) * (c + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hc (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have q := (upper_sq hr hr1).2.1
  have h := up_poly (H := 1) (Q := Q + δ) hr hr1 hL hs hu hm.le (fun A hA ↦ (hw A hA).le) hd
    zero_le_one le_rfl (hd0.trans a1).le (add_pos hd0' η0).le (by linarith) a3 (by linarith)
    (by rw [split_main hm]; linarith) (by
      refine le_trans ?_ num
      have n1 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 6/5*r^2 by positivity)
      have n2 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 6/5*r^2 by positivity)
      have n3 := mul_le_mul_of_nonneg_right (show r + 6/5*r^2 ≤ 1 by linarith) hδ.le
      linarith)
  rw [hm, sub_self, mul_zero, add_zero, mul_one] at h
  exact (mul_lt_mul_of_pos_right (by linarith) (poly_pos h0 hu hw)).trans_le h

/-- `num_four` with a margin. -/
theorem num_four_margin {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) :
    r*((1+r^2)/r*del r 3) + 6/5*r^2*del r 4 + 1/1000 ≤ 2*((1-r)*((1-r)-r^2))/(4:ℕ) := by
  have h0 : 0 < r := by linarith
  obtain ⟨-, -, d3, d4⟩ := upper_del hr h
  obtain ⟨-, q, m⟩ := upper_sq hr h
  have h3 := mul_le_mul q d3 (del_pos h0 3).le (by norm_num)
  have h4 := mul_le_mul q d4 (del_pos h0 4).le (by norm_num)
  have e : r*((1+r^2)/r*del r 3) = del r 3 + r^2*del r 3 := by field_simp
  rw [e]
  push_cast
  linarith

/-- `num_many` with a margin. -/
theorem num_many_margin {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) {n : ℕ} (hn : 4 ≤ n) :
    r*(2*((1+r^2)/r*del r n)) + 6/5*r^2*del r (n+1) + 1/(100*(n+1)) ≤
      2*((1-r)*((1-r)-r^2))/(n+1:ℕ) := by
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
  rw [le_div_iff₀ hn0, add_mul, show 1/(100*((n:ℝ)+1))*((n:ℝ)+1) = 1/100 by field_simp]
  have hd := del_pos h0 n
  have h1 := mul_le_mul_of_nonneg_left (del_succ_le h0 n) (show 0 ≤ 6/5*r^2 by positivity)
  have h2 : (2+2*r^2) + 6/5*r^2*r^2 ≤ 3 := by nlinarith
  have h3 : ((2+2*r^2)*del r n + 6/5*r^2*del r (n+1)) ≤ 3 * del r n := by
    have := mul_le_mul_of_nonneg_right h2 hd.le
    linarith
  have := mul_le_mul_of_nonneg_right h3 hn0.le
  linarith

/-- The correction for three rows lies strictly below the constant of `three_final`. -/
theorem del_three_lt {r : ℝ} (hr : 1/2 ≤ r) (h : r ≤ 1139/2000) : del r 3 < 133/10000 :=
  (del_mono (by linarith) h 3).trans_lt (by norm_num [del])

/-- `three_final` for full rows, with strict inequality. -/
theorem three_final_lt {r d u1 u2 u3 : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000)
    (hd0 : 0 ≤ d) (hd : d < 133/10000)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1+u2+u3 = 1) (hp : 0 < u2*u3+u1*u3+u1*u2) :
    (1-((1-r)+d))*(r^3*Y3 (r^4/(1+r^2+r^4)) 1 1 1 u1 u2 u3) +
      (((1-r)+d)*r^2 - (1-r)^2)*((1/r+r*(1-u1))*(u2*u3) + (1/r+r*(1-u2))*(u1*u3) +
        (1/r+r*(1-u3))*(u1*u2)) + (((1-r)+d)*r^3+(1-r)^3)*(u1*u2*u3) < 0 := by
  have h0 : 0 < r := by linarith
  have h := three_final (d := 133/10000) (g := 1) hr hr1 (by norm_num) le_rfl zero_le_one le_rfl
    h1 h2 h3 hs.le zero_le_one zero_le_one zero_le_one le_rfl le_rfl le_rfl rfl
  have hY := Y3_anti (show (0:ℝ) ≤ r^4/(1+r^2+r^4) by positivity) h1 h2 h3 hs.le
    zero_le_one zero_le_one zero_le_one le_rfl le_rfl le_rfl
  norm_num only [mul_one, one_mul] at h
  set Y := Y3 (r^4/(1+r^2+r^4)) 1 1 1 u1 u2 u3
  -- the loss is at most twice the sum of the pairs
  have hY2 : Y ≤ 2*(u2*u3+u1*u3+u1*u2) := by
    refine hY.trans ?_
    unfold Y3
    rw [max_eq_left (by linarith : 0 ≤ 1-u1), max_eq_left (by linarith : 0 ≤ 1-u2),
      max_eq_left (by linarith : 0 ≤ 1-u3)]
    have e : u1 = 1-u2-u3 := by linarith
    have p1 := mul_nonneg h1 h2
    have p2 := mul_nonneg h1 h3
    have p3 := mul_nonneg h2 h3
    have q1 := mul_nonneg p1 h3
    have q2 := mul_nonneg p1 h1
    have q3 := mul_nonneg p1 h2
    have q4 := mul_nonneg p2 h1
    have q5 := mul_nonneg p2 h3
    have q6 := mul_nonneg p3 h2
    have q7 := mul_nonneg p3 h3
    subst e
    nlinarith
  have q := (upper_sq hr hr1).2.1
  have hS : 1/r*(u2*u3+u1*u3+u1*u2) ≤ (1/r+r*(1-u1))*(u2*u3) + (1/r+r*(1-u2))*(u1*u3) +
        (1/r+r*(1-u3))*(u1*u2) := by
    have := mul_nonneg (mul_nonneg h0.le (show 0 ≤ 1-u1 by linarith)) (mul_nonneg h2 h3)
    have := mul_nonneg (mul_nonneg h0.le (show 0 ≤ 1-u2 by linarith)) (mul_nonneg h1 h3)
    have := mul_nonneg (mul_nonneg h0.le (show 0 ≤ 1-u3 by linarith)) (mul_nonneg h1 h2)
    linarith
  set P := u2*u3+u1*u3+u1*u2
  set S := (1/r+r*(1-u1))*(u2*u3) + (1/r+r*(1-u2))*(u1*u3) + (1/r+r*(1-u3))*(u1*u2)
  have grow : 0 < r^2*S + r^3*(u1*u2*u3) - r^3*Y := by
    have a1 := mul_le_mul_of_nonneg_left hS (sq_nonneg r)
    have a2 := mul_le_mul_of_nonneg_left hY2 (pow_pos h0 3).le
    have a3 : r^2*(1/r*P) = r*P := by field_simp
    have a4 : r^3*(2*P) < r*P := by
      have : 2*r^3 < r := by nlinarith
      nlinarith
    have a5 : 0 ≤ r^3*(u1*u2*u3) := by positivity
    linarith
  have := mul_pos (sub_pos.mpr hd) grow
  linarith

end Total.Row
