import MoreTransversals.TiltPair

/-!
# The full bounds with two helpers

At a minimizer with potential one: a label with one blocker `j` has potential at least
`(f - 1 + h / (1 + t)) / (1 + t)`, where `f` is the free mass of row `j` and `h` its helper mass,
and at least `x / (x + t)`, `x` the excess of `j`. With two blockers of excesses `x`, `y` the bound
is `(x + y - 1) / (1 + 4 * t + 2 * t ^ 2)`. See Section 5 of the paper.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed bl deg mem_bl bl_eq_empty)
open Potential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : (ι → κ) → ℝ} {X : ι → κ} {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ}
  {F : Finset (ι → κ)}

theorem free_eq (h : Closed G d F) (i : ι) : (free G X i : ℝ) = d * fm G d X i := by
  rw [fm, mul_div_cancel₀ _ h.d_pos.ne']

/-- A label without neighbours in its own row. -/
theorem deg_self (h : Closed G d F) (u : ι × κ) : deg G u u.1 = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ e ↦ h.rows _ _ e rfl)

/-- At most `d` labels of a row have the only blocker `k`. -/
theorem blocked_by (h : Closed G d F) (j k : ι) : #{b | bl G X (j, b) = {k}} ≤ d := by
  refine le_trans (card_le_card fun b hb ↦ ?_) (h.deg_le (k, X k) j)
  have h1 := (mem_filter.1 hb).2
  have h2 : k ∈ bl G X (j, b) := by rw [h1]; exact mem_singleton_self _
  exact mem_filter.2 ⟨mem_univ _, (mem_bl.1 h2).symm⟩

variable (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 < t)
  (hmin : ∀ Y ∈ F, 1 ≤ pot Q (d * t) univ Y)
include h hX hQ ht hmin

/-- From a mass of good labels to the potential. -/
theorem from_mass {W : ι → κ} (k : ι) (Z : Finset κ) {a : ℝ} (ha : 0 ≤ a) (hZ : d * a ≤ #Z)
    (hW : ∀ b ∈ Z, update W k b ∈ F) : a ≤ (a + t) * pot Q (d * t) univ W := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  set w := pot Q (d * t) univ W
  have hw : 0 ≤ w := pot_nonneg hQ hs
  have h1 : (#Z : ℝ) ≤ (#Z + d * t) * w := by
    calc
      (#Z : ℝ) = ∑ _b ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ Z, pot Q (d * t) univ (update W k b) := sum_le_sum fun b hb ↦ hmin _ (hW b hb)
      _ ≤ (#Z + d * t) * pot Q (d * t) (univ.erase k) W := sum_pot_update_le hQ hs Z k
      _ ≤ _ := by
        gcongr
        exact pot_erase_le hQ hs k
  rcases le_total 1 w with hw1 | hw1
  · nlinarith
  · have : d * a * (1 - w) ≤ #Z * (1 - w) := mul_le_mul_of_nonneg_right hZ (by linarith)
    refine le_of_mul_le_mul_left ?_ hd
    nlinarith

/-- A label `u` with blocker `y.1`, and `y` with blocker `k`: change `k`, then `y`, then `u`. -/
theorem chain_mass {u y : ι × κ} {k : ι} (hu : bl G X u = {y.1}) (hy : bl G X y = {k})
    (huy : ¬ G.Adj u y) (hk : k ≠ u.1) :
    max (ex G d X k - deg G u k / d) 0 ≤ (max (ex G d X k - deg G u k / d) 0 + t) *
      pot Q (d * t) univ (update (update X u.1 u.2) y.1 y.2) := by
  have hd := h.d_pos
  have hyu : y.1 ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  have hky : k ≠ y.1 := fun e ↦ h.self_notMem X y (by rw [hy, ← e]; exact mem_singleton_self _)
  refine from_mass h hX hQ ht hmin k
    {b | bl G X (k, b) = ∅ ∧ ¬ G.Adj u (k, b) ∧ ¬ G.Adj y (k, b)} (le_max_right _ _) ?_
    fun b hb ↦ ?_
  · set Z : Finset κ := {b | bl G X (k, b) = ∅ ∧ ¬ G.Adj u (k, b) ∧ ¬ G.Adj y (k, b)} with hZ
    have h1 : free G X k ≤ #Z + deg G u k + deg G y k := by
      refine (card_le_card fun b hb ↦ ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [mem_filter, mem_univ, true_and, mem_union, Z] at hb ⊢
      tauto
    have h2 : (free G X k : ℝ) ≤ #Z + deg G u k + deg G y k := by exact_mod_cast h1
    have h3 : (deg G y k : ℝ) ≤ d := by exact_mod_cast h.deg_le y k
    rw [free_eq h] at h2
    have h4 : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ deg G u k := Nat.cast_nonneg _
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub, mul_div_cancel₀ _ hd.ne', ex,
      mul_max_of_nonneg _ _ hd.le, mul_zero]
    refine max_le ?_ h4
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  · obtain ⟨b1, b2, b3⟩ := (mem_filter.1 hb).2
    have := h.move_three hX (y := y) (z := (k, b)) (u := u) b1 (by simp [hy]) b3
      (by simp [hu]) huy b2
    rwa [update_comm hyu.symm, update_comm hk.symm, update_comm hky.symm]

/-- **One blocker, first bound.** -/
theorem single_one {u : ι × κ} {j : ι} (hu : bl G X u = {j}) :
    ex G d X j / (ex G d X j + t) ≤ pot Q (d * t) univ (update X u.1 u.2) := by
  have hd := h.d_pos
  have hj : j ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  have x0 := ex_nonneg (G := G) (d := d) (X := X) j
  rw [div_le_iff₀ (by linarith), mul_comm]
  refine from_mass h hX hQ ht hmin j {b | bl G X (j, b) = ∅ ∧ ¬ G.Adj u (j, b)} x0 ?_
    fun b hb ↦ ?_
  · set Z : Finset κ := {b | bl G X (j, b) = ∅ ∧ ¬ G.Adj u (j, b)} with hZ
    have h1 : free G X j ≤ #Z + deg G u j := by
      refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, Z] at hb ⊢
      tauto
    have h2 : (free G X j : ℝ) ≤ #Z + deg G u j := by exact_mod_cast h1
    have h3 : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
    rw [free_eq h] at h2
    rw [ex, mul_max_of_nonneg _ _ hd.le, mul_zero]
    exact max_le (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
    have := h.move_two hX (y := (j, b)) (u := u) b1 (by simp [hu]) b2
    rwa [update_comm hj] at this

/-- **One blocker, second bound**, with the full coefficient `1 / (1 + t)` of the second helper. -/
theorem single_two {u : ι × κ} {j : ι} (hu : bl G X u = {j}) :
    (fm G d X j - 1 + hm G d X j / (1 + t)) / (1 + t) ≤
      pot Q (d * t) univ (update X u.1 u.2) := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  set w := pot Q (d * t) univ (update X u.1 u.2)
  have hw : 0 ≤ w := pot_nonneg hQ hs
  have hj : j ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  have f0 := fm_nonneg h (X := X) j
  have f2 := fm_le h (X := X) j
  have g0 := hm_nonneg h (X := X) j
  have g2 := hm_le h (X := X) j
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / (1 + t) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : A * (1 + t) = 1 := by rw [hA]; field_simp
  have hA2 : A ≤ 1 := by nlinarith
  have goal_eq : (fm G d X j - 1 + hm G d X j / (1 + t)) / (1 + t) =
      A * (fm G d X j - 1 + A * hm G d X j) := by rw [hA]; ring
  rw [goal_eq]
  have cap : fm G d X j - 1 + A * hm G d X j + t * A * (2 - fm G d X j) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left g2 hA0.le
    have e : A * (2 - fm G d X j) + t * A * (2 - fm G d X j) = 2 - fm G d X j := by
      linear_combination (2 - fm G d X j) * hA1
    linarith
  have cap0 : 0 ≤ t * A * (2 - fm G d X j) := by
    have : 0 ≤ 2 - fm G d X j := by linarith
    positivity
  rcases le_total 1 w with hw1 | hw1
  · nlinarith
  -- the weights of the labels of row `j`
  let en (b : κ) : ℝ := if #(bl G X (j, b)) = 1 then ∑ k ∈ bl G X (j, b), (deg G u k : ℝ) else 0
  let φ (b : κ) : ℝ := if bl G X (j, b) = ∅ then 1 - w else
    A * ((1 - w) * (cr G d X (j, b) - en b / d) - t * w)
  have en0 (b) : 0 ≤ en b := by
    simp only [en]
    split_ifs
    · exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · exact le_rfl
  have hφ1 (b) : φ b ≤ 1 - w := by
    simp only [φ]
    split_ifs with h0
    · exact le_rfl
    · have h1 := cr_le h (X := X) (j, b)
      rw [if_neg h0] at h1
      have h2 : 0 ≤ en b / d := div_nonneg (en0 b) hd.le
      have h3 : (1 - w) * (cr G d X (j, b) - en b / d) ≤ (1 - w) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : 0 ≤ t * w := by positivity
      calc
        _ ≤ A * ((1 - w) * 1) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
        _ ≤ 1 * ((1 - w) * 1) := mul_le_mul_of_nonneg_right hA2 (by linarith)
        _ = _ := by ring
  let Y : Finset κ := {b | ¬ G.Adj u (j, b)}
  let v (b : κ) : ℝ := pot Q (d * t) univ (update (update X u.1 u.2) j b)
  have low (b : κ) (hb : b ∈ Y) : φ b ≤ max (v b - w) 0 := by
    have hub : ¬ G.Adj u (j, b) := (mem_filter.1 hb).2
    have tw : 0 ≤ t * w := by positivity
    simp only [φ]
    split_ifs with h0
    · have h1 := hmin _ (h.move_two hX (y := (j, b)) (u := u) h0 (by simp [hu]) hub)
      rw [update_comm hj] at h1
      exact le_max_of_le_left (by simp only [v]; linarith)
    · by_cases h1 : #(bl G X (j, b)) = 1
      · obtain ⟨k, hk⟩ := card_eq_one.1 h1
        have e1 : en b = deg G u k := by simp [en, hk]
        rw [cr_single hk, e1]
        have small (hz : ex G d X k - deg G u k / d ≤ 0) :
            A * ((1 - w) * (ex G d X k - deg G u k / d) - t * w) ≤ max (v b - w) 0 := by
          refine le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos hA0.le ?_)
          have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - w) hz
          linarith
        by_cases hku : k = u.1
        · subst hku
          rw [deg_self h, Nat.cast_zero, zero_div, sub_zero] at small ⊢
          rcases (ex_nonneg (G := G) (d := d) (X := X) u.1).eq_or_lt with h2 | h2
          · exact small h2.symm.le
          · have h3 := chain_near h hX hQ ht hmin (y := (j, b)) hu hk hub h2
            have h4 := ex_le h (X := X) u.1
            refine le_max_of_le_left ?_
            have h5 : (1 - w) * ex G d X u.1 ≤ (1 - w) * 1 :=
              mul_le_mul_of_nonneg_left h4 (by linarith)
            have h6 : A * ((1 - w) * ex G d X u.1 - t * w) ≤ A * (1 - w) :=
              mul_le_mul_of_nonneg_left (by linarith) hA0.le
            have h7 : A * (1 - w) ≤ 1 * (1 - w) := mul_le_mul_of_nonneg_right hA2 (by linarith)
            simp only [v]
            linarith
        · rcases le_total (ex G d X k - deg G u k / d) 0 with hz | hz
          · exact small hz
          · have h2 := chain_mass h hX hQ ht hmin (y := (j, b)) hu hk hub hku
            rw [max_eq_left hz] at h2
            have a1 : ex G d X k - deg G u k / d ≤ 1 := by
              have : (0 : ℝ) ≤ deg G u k / d := by positivity
              linarith [ex_le h (X := X) k]
            change _ ≤ (_ + t) * v b at h2
            generalize ex G d X k - deg G u k / d = a at *
            rcases le_total (v b - w) 0 with hv | hv
            · refine le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos hA0.le ?_)
              nlinarith
            · refine le_max_of_le_left ?_
              have h3 : (1 - w) * a - t * w ≤ (1 + t) * (v b - w) := by nlinarith
              calc
                _ ≤ A * ((1 + t) * (v b - w)) := mul_le_mul_of_nonneg_left h3 hA0.le
                _ = _ := by rw [← mul_assoc, hA1, one_mul]
      · refine le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos hA0.le ?_)
        have e1 : en b = 0 := by simp [en, h1]
        have e2 : cr G d X (j, b) = 0 := by rw [cr, if_neg h1]
        rw [e1, e2]
        simpa using tw
  have up : ∑ b ∈ Y, max (v b - w) 0 ≤ d * t * w := by
    have e : ∑ b ∈ Y, max (v b - w) 0 = ∑ b ∈ Y with w ≤ v b, (v b - w) := by
      refine Eq.trans ?_ (sum_filter (fun b ↦ w ≤ v b) fun b ↦ v b - w).symm
      refine sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    have h1 := sum_pot_update_le hQ hs (X := update X u.1 u.2) {b ∈ Y | w ≤ v b} j
    have h2 := mul_le_mul_of_nonneg_left (pot_erase_le hQ hs (X := update X u.1 u.2) j)
      (by positivity : (0 : ℝ) ≤ #{b ∈ Y | w ≤ v b} + d * t)
    rw [e, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change ∑ b ∈ Y with w ≤ v b, v b ≤ _ at h1
    change _ ≤ (_ + _) * w at h2
    linarith
  have hen : ∑ b, en b ≤ d * (d - deg G u j) := by
    have e (b : κ) : en b = ∑ k, if bl G X (j, b) = {k} then (deg G u k : ℝ) else 0 := by
      simp only [en]
      split_ifs with h1
      · obtain ⟨k, hk⟩ := card_eq_one.1 h1
        simp [hk]
      · refine (sum_eq_zero fun k _ ↦ if_neg fun e ↦ h1 ?_).symm
        rw [e, card_singleton]
    simp only [e]
    rw [sum_comm]
    have h1 (k : ι) : ∑ b, (if bl G X (j, b) = {k} then (deg G u k : ℝ) else 0) ≤
        if k = j then 0 else d * (deg G u k : ℝ) := by
      split_ifs with hk
      · refine (sum_eq_zero fun b _ ↦ if_neg fun e ↦ ?_).le
        exact h.self_notMem X (j, b) (by rw [e, hk]; exact mem_singleton_self _)
      · rw [← sum_filter, sum_const, nsmul_eq_mul]
        gcongr
        exact blocked_by h j k
    refine (sum_le_sum fun k _ ↦ h1 k).trans ?_
    have h2 : (∑ k, deg G u k : ℝ) ≤ d := by exact_mod_cast h.sum_deg_le u
    rw [← add_sum_erase _ _ (mem_univ j)] at h2 ⊢
    rw [if_pos rfl, zero_add, sum_congr rfl fun k hk ↦ if_neg (ne_of_mem_erase hk), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  have hφs : d * ((1 - w) * (fm G d X j - 1 + A * hm G d X j) -
      A * (t * w) * (2 - fm G d X j)) ≤ ∑ b, φ b - deg G u j * (1 - w) := by
    have e (b : κ) : φ b = (1 - w) * (if bl G X (j, b) = ∅ then 1 else 0) +
        A * (1 - w) * cr G d X (j, b) - A * (1 - w) / d * en b -
          A * (t * w) * (if bl G X (j, b) = ∅ then 0 else 1) := by
      simp only [φ]
      split_ifs with h0
      · simp [cr, en, h0]
      · ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole]
    rw [sum_blocked h]
    change _ ≤ (1 - w) * (free G X j : ℝ) + _ - _ - _ - _
    have e2 : ∑ b, cr G d X (j, b) = d * hm G d X j := by rw [hm, mul_div_cancel₀ _ hd.ne']
    have h1 : A * (1 - w) / d * ∑ b, en b ≤ A * (1 - w) * (d - deg G u j) := by
      have : 0 ≤ A * (1 - w) / d := div_nonneg (mul_nonneg hA0.le (by linarith)) hd.le
      calc
        _ ≤ A * (1 - w) / d * (d * (d - deg G u j)) := mul_le_mul_of_nonneg_left hen this
        _ = _ := by field_simp
    have h2 : A * (1 - w) * (d - deg G u j) ≤ 1 * (1 - w) * (d - deg G u j) := by
      have : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
      have w1 : 0 ≤ 1 - w := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 w1) (by linarith)
    rw [e2, free_eq h]
    linarith
  have hsplit : ∑ b, φ b - deg G u j * (1 - w) ≤ ∑ b ∈ Y, φ b := by
    have h3 := sum_filter_add_sum_filter_not univ (fun b ↦ ¬ G.Adj u (j, b)) φ
    have h4 : ∑ b with ¬ ¬ G.Adj u (j, b), φ b ≤ deg G u j * (1 - w) := by
      refine (sum_le_sum fun b _ ↦ hφ1 b).trans (le_of_eq ?_)
      simp only [not_not, sum_const, nsmul_eq_mul, deg]
    change ∑ b ∈ Y, φ b + _ = _ at h3
    linarith
  have total := hφs.trans (hsplit.trans ((sum_le_sum low).trans up))
  have total' : (1 - w) * (fm G d X j - 1 + A * hm G d X j) -
      A * (t * w) * (2 - fm G d X j) ≤ t * w := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  have h1 := mul_le_mul_of_nonneg_right cap hw
  have h2 : fm G d X j - 1 + A * hm G d X j ≤ (1 + t) * w := by linarith
  calc
    _ ≤ A * ((1 + t) * w) := mul_le_mul_of_nonneg_left h2 hA0.le
    _ = w := by rw [← mul_assoc, hA1, one_mul]

omit h hX hQ ht hmin in
/-- Pairs avoiding a graph whose degrees are at most `D`. -/
theorem pair_count {y z D p : ℝ} (hD : 0 < D) (hy : y ≤ 2 * D) (hz : z ≤ 2 * D)
    (hs : 2 * D ≤ y + z) (h1 : y * (z - D) ≤ p) (h2 : z * (y - D) ≤ p) :
    (y + z) * (y + z - 2 * D) / 4 ≤ p := by
  rcases le_total y z with e | e
  · nlinarith [mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 hz),
      mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 hs)]
  · nlinarith [mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 hy),
      mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 hs)]

/-- **Two blockers.** -/
theorem double {u : ι × κ} {j k : ι} (hjk : j ≠ k) (hu : bl G X u = {j, k})
    (hS : 1 < ex G d X j + ex G d X k) :
    (ex G d X j + ex G d X k - 1) / (1 + 4 * t + 2 * t ^ 2) ≤
      pot Q (d * t) univ (update X u.1 u.2) := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  set w := pot Q (d * t) univ (update X u.1 u.2)
  have hw : 0 ≤ w := pot_nonneg hQ hs
  have hju : j ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; simp)
  have hku : k ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; simp)
  let Y : Finset κ := {b | bl G X (j, b) = ∅ ∧ ¬ G.Adj u (j, b)}
  let Z (b : κ) : Finset κ :=
    {a | (bl G X (k, a) = ∅ ∧ ¬ G.Adj u (k, a)) ∧ ¬ G.Adj (j, b) (k, a)}
  let Z0 : Finset κ := {a | bl G X (k, a) = ∅ ∧ ¬ G.Adj u (k, a)}
  let W : κ → ℝ := fun b ↦ if b ∈ Y then #(Z b) + d * t else 0
  set p : ℝ := ∑ b ∈ Y, (#(Z b) : ℝ)
  have hcard (B : Finset κ) : (#B : ℝ) ≤ 2 * d := by
    have : #B ≤ 2 * d := h.size ▸ card_le_univ B
    exact_mod_cast this
  have hZ0 (b : κ) : (#(Z b) : ℝ) ≤ #Z0 := by
    exact_mod_cast card_le_card fun a ha ↦ by
      simp only [mem_filter, mem_univ, true_and, Z, Z0] at ha ⊢
      exact ha.1
  have hZb (b : κ) : (#Z0 : ℝ) - d ≤ #(Z b) := by
    have h1 : #Z0 ≤ #(Z b) + deg G (j, b) k := by
      refine (card_le_card fun a ha ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, Z, Z0] at ha ⊢
      tauto
    have h2 : (#Z0 : ℝ) ≤ #(Z b) + deg G (j, b) k := by exact_mod_cast h1
    have h3 : (deg G (j, b) k : ℝ) ≤ d := by exact_mod_cast h.deg_le (j, b) k
    linarith
  have hp1 : (#Y : ℝ) * (#Z0 - d) ≤ p := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ ↦ hZb b
  have hp2 : (#Z0 : ℝ) * (#Y - d) ≤ p := by
    have e : p = ∑ a ∈ Z0, (#{b ∈ Y | ¬ G.Adj (j, b) (k, a)} : ℝ) := by
      have e1 (b : κ) : (#(Z b) : ℝ) = ∑ a ∈ Z0, if ¬ G.Adj (j, b) (k, a) then 1 else 0 := by
        rw [sum_boole]
        congr 2
        ext a
        simp [Z, Z0]
      simp only [p, e1]
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ by rw [sum_boole]
    rw [e, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a _ ↦ ?_
    have h1 : #Y ≤ #{b ∈ Y | ¬ G.Adj (j, b) (k, a)} + deg G (k, a) j := by
      refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, G.adj_comm (k, a)] at hb ⊢
      tauto
    have h2 : (#Y : ℝ) ≤ #{b ∈ Y | ¬ G.Adj (j, b) (k, a)} + deg G (k, a) j := by
      exact_mod_cast h1
    have h3 : (deg G (k, a) j : ℝ) ≤ d := by exact_mod_cast h.deg_le (k, a) j
    linarith
  have xj := ex_le h (X := X) j
  have xk := ex_le h (X := X) k
  have hfree (i : ι) (hi : 0 < ex G d X i) : (free G X i : ℝ) = d * (1 + ex G d X i) := by
    have h1 : 0 < fm G d X i - 1 := by
      by_contra hn
      rw [ex, max_eq_right (by linarith)] at hi
      exact lt_irrefl _ hi
    rw [ex, max_eq_left h1.le, free_eq h]
    ring
  have hsum : d * (1 + (ex G d X j + ex G d X k)) ≤ (#Y : ℝ) + #Z0 := by
    have h1 : free G X j ≤ #Y + deg G u j := by
      refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, Y] at hb ⊢
      tauto
    have h2 : free G X k ≤ #Z0 + deg G u k := by
      refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, Z0] at hb ⊢
      tauto
    have h3 : deg G u j + deg G u k ≤ d := by
      refine le_trans ?_ (h.sum_deg_le u)
      rw [← sum_pair hjk]
      exact sum_le_sum_of_subset (subset_univ _)
    have h4 : (free G X j + free G X k : ℝ) ≤ #Y + #Z0 + d := by
      exact_mod_cast (by omega : free G X j + free G X k ≤ #Y + #Z0 + d)
    rw [hfree j (by linarith), hfree k (by linarith)] at h4
    linarith
  -- all pairs are allowed
  have h1 : p ≤ ∑ b, W b * pot Q (d * t) univ (update (update X u.1 u.2) j b) := by
    have e : ∑ b, W b * pot Q (d * t) univ (update (update X u.1 u.2) j b) =
        ∑ b ∈ Y, (#(Z b) + d * t) * pot Q (d * t) univ (update (update X u.1 u.2) j b) := by
      simp only [W, ite_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [e]
    refine sum_le_sum fun b hb ↦ ?_
    obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
    calc
      (#(Z b) : ℝ) = ∑ _a ∈ Z b, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ Z b, pot Q (d * t) univ (update (update (update X u.1 u.2) j b) k a) := by
        refine sum_le_sum fun a ha ↦ ?_
        obtain ⟨⟨a1, a2⟩, a3⟩ := (mem_filter.1 ha).2
        have := h.move_three hX (y := (j, b)) (z := (k, a)) (u := u) a1 (by simp [b1]) a3
          (by simp [hu]) b2 a2
        rw [update_comm hju.symm, update_comm hku.symm, update_comm hjk]
        exact hmin _ this
      _ ≤ (#(Z b) + d * t) * pot Q (d * t) (univ.erase k)
          (update (update X u.1 u.2) j b) := sum_pot_update_le hQ hs (Z b) k
      _ ≤ _ := by
        gcongr
        exact pot_erase_le hQ hs k
  have h2 : ∑ b, W b * pot Q (d * t) univ (update (update X u.1 u.2) j b) ≤
      (∑ b, W b + d * t * (#Z0 + d * t)) * w := by
    refine (sum_mul_pot_update_le hQ hs (C := #Z0 + d * t) W (fun b ↦ ?_) j).trans ?_
    · simp only [W]
      split_ifs
      · linarith [hZ0 b]
      · positivity
    · have hW : 0 ≤ ∑ b, W b := sum_nonneg fun b _ ↦ by
        simp only [W]
        split_ifs <;> positivity
      gcongr
      exact pot_erase_le hQ hs j
  have h3 : ∑ b, W b = p + #Y * (d * t) := by
    simp only [W, sum_ite_mem, univ_inter, sum_add_distrib, sum_const, nsmul_eq_mul, p]
  rw [h3] at h2
  have h4 := h1.trans h2
  have hp := pair_count hd (hcard Y) (hcard Z0) (by nlinarith) hp1 hp2
  have hS2 : ex G d X j + ex G d X k ≤ 2 := by linarith
  set S := ex G d X j + ex G d X k
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 1 w with hw1 | hw1
  · nlinarith [sq_nonneg t]
  clear_value S p
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (#Y : ℝ) + #Z0 = d * σ := ⟨((#Y : ℝ) + #Z0) / d, by field_simp⟩
  rw [hσ] at hp hsum
  have s1 : 1 + S ≤ σ := le_of_mul_le_mul_left hsum hd
  have h5 : d * σ * (d * σ - 2 * d) / 4 * (1 - w) ≤ p * (1 - w) :=
    mul_le_mul_of_nonneg_right hp (by linarith)
  have h6 : p * (1 - w) ≤ d ^ 2 * ((σ * t + t ^ 2) * w) := by
    have : (p + #Y * (d * t) + d * t * (#Z0 + d * t)) * w =
        p * w + d ^ 2 * ((σ * t + t ^ 2) * w) := by
      linear_combination d * t * w * hσ
    linarith
  have h7 : σ * (σ - 2) / 4 * (1 - w) ≤ (σ * t + t ^ 2) * w := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < d ^ 2)
    linarith
  have h8 : σ * ((σ - 2) * (1 - w)) ≤ σ * ((4 * t + 2 * t ^ 2) * w) := by
    have : 0 ≤ (σ - 2) * (t ^ 2 * w) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h9 := le_of_mul_le_mul_left h8 (by linarith)
  have h10 : (S - 1) * (1 - w) ≤ (σ - 2) * (1 - w) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h11 : (S - 1) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) hw
  linarith

end Helpers
