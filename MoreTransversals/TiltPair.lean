module

public import MoreTransversals.Tilt

@[expose] public section

/-!
# Two helpers at a member of least potential

The potential is divided by its least value. The parameter of the potential is `d * t`. A label is
bounded from below through one helper, through two helpers in a chain, or through two helpers side
by side. All sums over rows are measured in units of `d`.
-/

namespace Potential

open Finset Function
open ConstantTen (bl mem_bl bl_eq_empty deg Closed)

/-! ### Numbers -/

/-- The bound for one row. The hypotheses `s1` and `s2` hold at a point `f₀` where the two estimates
for a row with few free labels meet. -/
theorem row_scalar {t q A c β f f₀ h r : ℝ} (ht : 0 < t) (hA : A = 1 / (1 + t))
    (hc0 : 0 < c) (hβ : β = (1 + q) * (2 + t) / 2) (hq0 : 0 ≤ q) (hqc : q ≤ c)
    (hc2 : c ≤ 1 / 2) (hcA : c ≤ A) (hf₀ : 0 ≤ f₀) (hf₁ : f₀ ≤ 1)
    (s1 : q * (2 - f₀) ≤ β * A * (1 - f₀)) (s2 : q * (f₀ + t) ≤ β * c * f₀)
    (h0 : 0 ≤ f) (h2 : f ≤ 2) (hh : 0 ≤ h) (r1 : f ≤ (f + t) * r)
    (r2 : f + A * h ≤ (2 + t) * r) :
    β * A ≤ A * max (f - 1 + c * h) 0 + β * r + A * q * max (f - 1) 0 - A * q * h -
      β * A * (f - 1) := by
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : A * (1 + t) = 1 := by rw [hA]; field_simp
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hft : 0 < f + t := by linarith
  set D := f / (f + t) with hD
  have hDe : D * (f + t) = f := by rw [hD]; field_simp
  have hD0 : 0 ≤ D := by positivity
  have hDr : D ≤ r := by rw [hD, div_le_iff₀ hft]; linarith
  rcases le_total 1 f with hf | hf
  · -- at least mass one is free
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ f - 1)]
    have m1 : f - 1 + c * h ≤ max (f - 1 + c * h) 0 := le_max_left _ _
    have m2 := mul_le_mul_of_nonneg_left m1 hA0.le
    have m3 : A * (q * h) ≤ A * (c * h) := by gcongr
    have m4 := mul_le_mul_of_nonneg_left hDr hβ0.le
    have key : β * A + β * A * (f - 1) ≤ A * (f - 1) + β * D + A * q * (f - 1) := by
      have e : A * (f - 1) + β * D + A * q * (f - 1) - (β * A + β * A * (f - 1)) =
          (1 + q) * t * (f - 1) * (2 - f) / (2 * (1 + t) * (f + t)) := by
        rw [hD, hβ, hA]
        field_simp
        ring
      have : 0 ≤ (1 + q) * t * (f - 1) * (2 - f) / (2 * (1 + t) * (f + t)) := by
        have := sub_nonneg.2 hf
        have := sub_nonneg.2 h2
        positivity
      linarith
    linarith
  · -- less than mass one is free
    rw [max_eq_right (by linarith : f - 1 ≤ 0), mul_zero, add_zero]
    have hDA : D - A * f = A * (1 - f) * D := by
      rw [hD, hA]
      field_simp
      ring
    have hqA : q ≤ β * A := by
      have : 1 ≤ β := by rw [hβ]; nlinarith
      nlinarith
    have m0 : 0 ≤ max (f - 1 + c * h) 0 := le_max_right _ _
    rcases le_total f f₀ with hff | hff
    · -- few free labels: use the singles
      have t1 : q * (2 - f) ≤ β * A * (1 - f) := by nlinarith
      have t2 := mul_le_mul_of_nonneg_right t1 hD0
      have hw : 0 ≤ β - q * (2 + t) := by
        rw [hβ]
        nlinarith
      have t3 := mul_le_mul_of_nonneg_left hDr hw
      have t4 := mul_le_mul_of_nonneg_left r2 hq0
      have t5 : (2 + t) * D = f + (2 - f) * D := by linarith
      have t6 : q * ((2 + t) * D) = q * (f + (2 - f) * D) := by rw [t5]
      have t7 : β * (D - A * f) = β * (A * (1 - f) * D) := by rw [hDA]
      have t8 := mul_nonneg hA0.le m0
      nlinarith
    · -- more free labels: use the bound for the row itself
      have t1 : q ≤ β * c * D := by
        have h1 : q * (f + t) ≤ β * c * f := by
          have : 0 ≤ (β * c - q) * (f - f₀) := by
            refine mul_nonneg ?_ (by linarith)
            by_contra hn
            have : (β * c - q) * f₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hf₀
            nlinarith
          nlinarith
        rw [hD, mul_div_assoc', le_div_iff₀ hft]
        exact h1
      have hqc' : q / c ≤ 1 := (div_le_one hc0).2 hqc
      have hqc0 : 0 ≤ q / c := by positivity
      have ec : q / c * c = q := div_mul_cancel₀ _ hc0.ne'
      have t2 : q / c * (f - 1 + c * h) ≤ max (f - 1 + c * h) 0 := by
        rcases le_total (f - 1 + c * h) 0 with hn | hn
        · exact (mul_nonpos_of_nonneg_of_nonpos hqc0 hn).trans m0
        · exact (mul_le_of_le_one_left hn hqc').trans (le_max_left _ _)
      have t3 := mul_le_mul_of_nonneg_left t2 hA0.le
      have t4 : A * (q / c * (f - 1 + c * h)) = A * q * h - A * (1 - f) * (q / c) := by
        calc
          _ = A * ((q / c * c) * h) - A * (1 - f) * (q / c) := by ring
          _ = _ := by rw [ec]; ring
      have t5 : q / c ≤ β * D := by rw [div_le_iff₀ hc0]; linarith
      have t6 := mul_le_mul_of_nonneg_left t5 (mul_nonneg hA0.le (by linarith : 0 ≤ 1 - f))
      have t7 : β * (D - A * f) = β * (A * (1 - f) * D) := by rw [hDA]
      have t8 := mul_le_mul_of_nonneg_left hDr hβ0.le
      nlinarith

/-- Two blockers cost no more than their charges. -/
theorem two_scalar {t q A S V : ℝ} (ht : 0 < t) (hA : A = 1 / (1 + t)) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) (hS2 : S ≤ 2) (hV : 0 ≤ V)
    (hp : 1 < S → S - 1 ≤ (1 + 8 * t + 2 * t ^ 2) * V) :
    A * (1 + (q + 1 / 2) * S) - 1 - (1 + q) * (2 + t) / 2 * A ≤ V := by
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : A * (1 + t) = 1 := by rw [hA]; field_simp
  suffices h : (1 + (q + 1 / 2) * S) - (1 + t) - (1 + q) * (2 + t) / 2 ≤ (1 + t) * V by
    have := mul_le_mul_of_nonneg_left h hA0.le
    have e : A * ((1 + t) * V) = V := by rw [← mul_assoc, hA1, one_mul]
    rw [e] at this
    linarith
  rcases le_or_gt S 1 with h1 | h1
  · have : 0 ≤ (1 + t) * V := by positivity
    nlinarith
  · have h2 := hp h1
    have hB : 0 < 1 + 8 * t + 2 * t ^ 2 := by positivity
    -- the value at `S = 2`
    have h3 : ((1 + q) * (2 - t) / 2 - (1 + t)) * (1 + 8 * t + 2 * t ^ 2) ≤ 1 + t := by
      rcases le_total ((1 + q) * (2 - t) / 2 - (1 + t)) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h hB.le).trans (by linarith)
      · have h4 : (1 + q) * (2 - t) / 2 - (1 + t) ≤ 1 / 2 - 7 * t / 4 := by
          have : t ≤ 2 := by nlinarith
          nlinarith
        refine (mul_le_mul_of_nonneg_right h4 hB.le).trans ?_
        nlinarith [sq_nonneg t, sq_nonneg (t - 1 / 10), pow_pos ht 3]
    have h5 : (1 + (q + 1 / 2) * S) - (1 + t) - (1 + q) * (2 + t) / 2 ≤
        (S - 1) * ((1 + q) * (2 - t) / 2 - (1 + t)) := by
      have : 0 ≤ (2 - S) * (1 / 2 + t + (1 + q) * t / 2) := by
        have := sub_nonneg.2 hS2
        positivity
      linarith
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ S - 1)
    have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + t)
    refine le_of_mul_le_mul_right ?_ hB
    nlinarith

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : (ι → κ) → ℝ} {s : ℝ} {X : ι → κ}

/-- Labels with weights between `0` and `C` written into row `i`. -/
theorem sum_mul_pot_update_le (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) {C : ℝ} (w : κ → ℝ)
    (hw : ∀ a, w a ≤ C) (i : ι) :
    ∑ a, w a * pot Q s univ (update X i a) ≤
      (∑ a, w a + s * C) * pot Q s (univ.erase i) X := by
  have e : ∑ a, w a * pot Q s univ (update X i a) =
      ∑ τ, Q τ * ((∑ a, w a + s * w (τ i)) * agr s (univ.erase i) X τ) := by
    simp only [pot, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    have e1 (a : κ) : agr s univ (update X i a) τ =
        (1 + if a = τ i then s else 0) * agr s (univ.erase i) X τ := by
      rw [agr_univ i, agr_update (notMem_erase i _), update_self]
      split_ifs <;> simp
    have e2 : ∑ a, w a * (1 + if a = τ i then s else 0) = ∑ a, w a + s * w (τ i) := by
      simp only [mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
        if_true]
      ring
    rw [← e2, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [e1]
    ring
  rw [e, pot, mul_sum]
  refine sum_le_sum fun τ _ ↦ ?_
  have h1 := mul_nonneg (hQ τ) (agr_nonneg (S := univ.erase i) (X := X) (τ := τ) hs)
  have h2 := mul_le_mul_of_nonneg_left (hw (τ i)) hs
  nlinarith

section

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

/-- The mass of the free labels of a row. -/
noncomputable def fm (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (i : ι) :
    ℝ := free G X i / d

/-- The mass of free labels above one. -/
noncomputable def ex (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (i : ι) :
    ℝ := max (fm G d X i - 1) 0

/-- For a label with one blocker, the excess of the blocker. Otherwise zero. -/
noncomputable def cr (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ)
    (u : ι × κ) : ℝ := if #(bl G X u) = 1 then ∑ k ∈ bl G X u, ex G d X k else 0

noncomputable def hm (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (i : ι) :
    ℝ := (∑ a, cr G d X (i, a)) / d

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
theorem fm_nonneg (i : ι) : 0 ≤ fm G d X i := by have := h.d_pos; unfold fm; positivity

theorem fm_le (i : ι) : fm G d X i ≤ 2 := by
  have h1 : (free G X i : ℝ) ≤ ((2 * d : ℕ) : ℝ) := Nat.cast_le.2 (free_le h i)
  rw [fm, div_le_iff₀ h.d_pos]
  simpa using h1

omit h in
omit [DecidableEq κ] in
theorem ex_nonneg (i : ι) : 0 ≤ ex G d X i := le_max_right _ _

theorem ex_le (i : ι) : ex G d X i ≤ 1 := max_le (by linarith [fm_le h (X := X) i]) zero_le_one

omit h in
omit [DecidableEq κ] in
theorem cr_nonneg (u : ι × κ) : 0 ≤ cr G d X u := by
  unfold cr
  split_ifs
  · exact sum_nonneg fun k _ ↦ ex_nonneg k
  · exact le_rfl

omit h in
omit [DecidableEq κ] in
theorem cr_single {u : ι × κ} {k : ι} (hu : bl G X u = {k}) : cr G d X u = ex G d X k := by
  simp [cr, hu]

theorem cr_le (u : ι × κ) : cr G d X u ≤ if bl G X u = ∅ then 0 else 1 := by
  by_cases h1 : #(bl G X u) = 1
  · obtain ⟨k, hk⟩ := card_eq_one.1 h1
    rw [cr_single hk, if_neg (by simp [hk])]
    exact ex_le h k
  · rw [cr, if_neg h1]
    split_ifs <;> norm_num

omit [DecidableEq κ] in
theorem hm_nonneg (i : ι) : 0 ≤ hm G d X i :=
  div_nonneg (sum_nonneg fun _ _ ↦ cr_nonneg _) h.d_pos.le

/-- The number of blocked labels of a row. -/
theorem sum_blocked (i : ι) :
    ∑ a, (if bl G X (i, a) = ∅ then (0 : ℝ) else 1) = d * (2 - fm G d X i) := by
  have hd := h.d_pos
  have e (a : κ) : (if bl G X (i, a) = ∅ then (0 : ℝ) else 1) =
      1 - if bl G X (i, a) = ∅ then 1 else 0 := by split_ifs <;> norm_num
  simp only [e]
  rw [sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, h.size]
  change _ - (free G X i : ℝ) = _
  rw [fm, mul_sub, mul_div_cancel₀ _ hd.ne']
  push_cast
  ring

theorem hm_le (i : ι) : hm G d X i ≤ 2 - fm G d X i := by
  rw [hm, div_le_iff₀ h.d_pos, mul_comm _ (d : ℝ), ← sum_blocked h]
  exact sum_le_sum fun a _ ↦ cr_le h _

variable (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 < t)
  (hv : pot Q (d * t) univ X = 1) (hmin : ∀ Y ∈ F, 1 ≤ pot Q (d * t) univ Y)
include hX hQ ht hmin

/-- Free labels of row `k` that avoid two given labels. -/
theorem chain_far {u y : ι × κ} {k : ι} (hu : bl G X u = {y.1}) (hy : bl G X y = {k})
    (huy : ¬ G.Adj u y) (hk : k ≠ u.1) {c : ℝ} (hc0 : 0 ≤ c) (hcA : c ≤ 1 / (1 + t)) :
    c * max (ex G d X k - (1 - deg G u y.1 / d)) 0 ≤
      pot Q (d * t) univ (update (update X u.1 u.2) y.1 y.2) := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  set w := pot Q (d * t) univ (update (update X u.1 u.2) y.1 y.2)
  have hw : 0 ≤ w := pot_nonneg hQ hs
  have hyu : y.1 ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  have hky : k ≠ y.1 := fun e ↦ h.self_notMem X y (by rw [hy, ← e]; exact mem_singleton_self _)
  set a := max (ex G d X k - (1 - deg G u y.1 / d)) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hdeg : (deg G u y.1 : ℝ) + deg G u k ≤ d := by
    have h1 : deg G u y.1 + deg G u k ≤ d := by
      refine le_trans ?_ (h.sum_deg_le u)
      rw [← sum_pair hky.symm]
      exact sum_le_sum_of_subset (subset_univ _)
    exact_mod_cast h1
  have ha1 : a ≤ 1 := by
    refine max_le ?_ zero_le_one
    have : (deg G u y.1 : ℝ) / d ≤ 1 := (div_le_one hd).2 (by exact_mod_cast h.deg_le u y.1)
    linarith [ex_le h (X := X) k]
  let Z : Finset κ := {b | bl G X (k, b) = ∅ ∧ ¬ G.Adj u (k, b) ∧ ¬ G.Adj y (k, b)}
  have hZ : d * a ≤ #Z := by
    have h1 : free G X k ≤ #Z + deg G u k + deg G y k := by
      refine (card_le_card fun b hb ↦ ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [mem_filter, mem_univ, true_and, mem_union, Z] at hb ⊢
      tauto
    have h2 : (free G X k : ℝ) ≤ #Z + deg G u k + deg G y k := by exact_mod_cast h1
    have h3 : (deg G y k : ℝ) ≤ d := by exact_mod_cast h.deg_le y k
    have h4 : (free G X k : ℝ) = d * fm G d X k := by rw [fm, mul_div_cancel₀ _ hd.ne']
    rcases le_total (ex G d X k - (1 - deg G u y.1 / d)) 0 with hn | hn
    · rw [ha, max_eq_right hn, mul_zero]
      exact Nat.cast_nonneg _
    · rw [ha, max_eq_left hn]
      have e : (d : ℝ) * (ex G d X k - (1 - deg G u y.1 / d)) =
          d * ex G d X k - d + deg G u y.1 := by
        field_simp
        ring
      rw [e]
      rcases le_total (fm G d X k - 1) 0 with hf | hf
      · rw [ex, max_eq_right hf]
        have : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
        linarith [(Nat.cast_nonneg (deg G u k) : (0 : ℝ) ≤ _)]
      · rw [ex, max_eq_left hf]
        linarith
  have h1 : (#Z : ℝ) ≤ (#Z + d * t) * w := by
    calc
      (#Z : ℝ) = ∑ _b ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ Z, pot Q (d * t) univ (update (update (update X u.1 u.2) y.1 y.2) k b) := by
        refine sum_le_sum fun b hb ↦ ?_
        obtain ⟨b1, b2, b3⟩ := (mem_filter.1 hb).2
        have := h.move_three hX (y := y) (z := (k, b)) (u := u) b1 (by simp [hy]) b3
          (by simp [hu]) huy b2
        rw [update_comm hyu.symm, update_comm hk.symm, update_comm hky.symm]
        exact hmin _ this
      _ ≤ (#Z + d * t) * pot Q (d * t) (univ.erase k)
          (update (update X u.1 u.2) y.1 y.2) := sum_pot_update_le hQ hs Z k
      _ ≤ _ := by
        gcongr
        exact pot_erase_le hQ hs k
  have h2 : a ≤ (a + t) * w := by
    rcases le_total 1 w with hw1 | hw1
    · nlinarith
    · have : d * a * (1 - w) ≤ #Z * (1 - w) := mul_le_mul_of_nonneg_right hZ (by linarith)
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith
  have h3 : a ≤ (1 + t) * w := h2.trans (by gcongr)
  calc
    c * a ≤ 1 / (1 + t) * ((1 + t) * w) := by gcongr
    _ = w := by field_simp

/-- The same bound when the blocker is the row of `u` itself. -/
theorem chain_near {u y : ι × κ} (hu : bl G X u = {y.1}) (hy : bl G X y = {u.1})
    (huy : ¬ G.Adj u y) (hf : 0 < ex G d X u.1) :
    1 ≤ pot Q (d * t) univ (update (update X u.1 u.2) y.1 y.2) := by
  have hd := h.d_pos
  have hyu : y.1 ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  have h1 : d < free G X u.1 := by
    have : 0 < fm G d X u.1 - 1 := by
      by_contra hn
      rw [ex, max_eq_right (by linarith)] at hf
      exact lt_irrefl _ hf
    have : 1 < (free G X u.1 : ℝ) / d := by unfold fm at this; linarith
    rw [one_lt_div hd] at this
    exact_mod_cast this
  obtain ⟨a, ha1, ha2⟩ : ∃ a, bl G X (u.1, a) = ∅ ∧ ¬ G.Adj y (u.1, a) := by
    by_contra hn
    push Not at hn
    have : free G X u.1 ≤ deg G y u.1 := card_le_card fun a ha ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact hn a ha
    have := h.deg_le y u.1
    omega
  have h2 := h.move_two hX (y := (u.1, a)) (u := y) ha1 (by simp [hy]) ha2
  have h3 := h.move _ h2 u (bl_eq_empty.2 fun j hj ↦ by
    by_cases e : j = y.1
    · subst e
      simp at hj
      exact huy hj
    · rw [update_of_ne e] at hj
      by_cases e' : j = u.1
      · subst e'
        exact h.rows _ _ hj rfl
      · rw [update_of_ne e'] at hj
        have := mem_bl.2 hj
        rw [hu, mem_singleton] at this
        exact e this)
  rw [update_comm hyu, update_idem] at h3
  exact hmin _ h3

/-- The bound for a label with one blocker `j`. -/
theorem single_pair {u : ι × κ} {j : ι} (hu : bl G X u = {j}) {c : ℝ} (hc0 : 0 ≤ c)
    (hc2 : c ≤ 1 / 2) (hcA : c ≤ 1 / (1 + t)) :
    1 / (1 + t) * max (fm G d X j - 1 + c * hm G d X j) 0 ≤
      pot Q (d * t) univ (update X u.1 u.2) := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  set w := pot Q (d * t) univ (update X u.1 u.2)
  have hw : 0 ≤ w := pot_nonneg hQ hs
  set f := fm G d X j with hf
  set g := hm G d X j with hg
  set A := 1 / (1 + t) with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A * (1 + t) = 1 := by rw [hA]; field_simp
  have hA2 : A ≤ 1 := by nlinarith
  have hj : j ≠ u.1 := fun e ↦ h.self_notMem X u (by rw [hu, ← e]; exact mem_singleton_self _)
  set e : ℝ := 1 - deg G u j / d with he
  have he0 : 0 ≤ e := by
    have : (deg G u j : ℝ) / d ≤ 1 := (div_le_one hd).2 (by exact_mod_cast h.deg_le u j)
    linarith
  have hde : d * (1 - e) = deg G u j := by rw [he]; field_simp; ring
  let Y : Finset κ := {b | ¬ G.Adj u (j, b)}
  have hY : (#Y : ℝ) = d * (1 + e) := by
    have h1 : #Y + deg G u j = 2 * d := by
      rw [← h.size, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
        fun b ↦ ¬ G.Adj u (j, b)]
      simp [Y, deg]
    have h2 : (#Y : ℝ) + deg G u j = 2 * d := by exact_mod_cast h1
    linarith
  -- the weights of the labels of row `j`
  let ψ : κ → ℝ := fun b ↦ (if bl G X (j, b) = ∅ then 1 else 0) + c * cr G d X (j, b)
  have hψ0 (b) : 0 ≤ ψ b := add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hc0 (cr_nonneg _))
  have hψ1 (b) : ψ b ≤ 1 := by
    have h1 := cr_le h (X := X) (j, b)
    simp only [ψ]
    split_ifs at h1 ⊢ <;> nlinarith [cr_nonneg (G := G) (d := d) (X := X) (j, b)]
  have hψs : ∑ b, ψ b = d * (f + c * g) := by
    simp only [ψ, sum_add_distrib, ← mul_sum, sum_boole]
    change (free G X j : ℝ) + _ = _
    rw [hf, hg, fm, hm]
    field_simp
  have low (b : κ) (hb : b ∈ Y) : ψ b - c * e * (if bl G X (j, b) = ∅ then 0 else 1) ≤
      pot Q (d * t) univ (update (update X u.1 u.2) j b) := by
    have hub : ¬ G.Adj u (j, b) := (mem_filter.1 hb).2
    have hp : 0 ≤ pot Q (d * t) univ (update (update X u.1 u.2) j b) := pot_nonneg hQ hs
    have hce : 0 ≤ c * e := mul_nonneg hc0 he0
    by_cases h0 : bl G X (j, b) = ∅
    · have h1 := hmin _ (h.move_two hX (y := (j, b)) (u := u) h0 (by simp [hu]) hub)
      rw [update_comm hj] at h1
      have h2 : cr G d X (j, b) = 0 := by simp [cr, h0]
      simp only [ψ, h0, h2, if_true]
      linarith
    · simp only [ψ, h0, if_false, zero_add, mul_one]
      by_cases h1 : #(bl G X (j, b)) = 1
      · obtain ⟨k, hk⟩ := card_eq_one.1 h1
        rw [cr_single hk]
        by_cases hku : k = u.1
        · subst hku
          rcases (ex_nonneg (G := G) (d := d) (X := X) u.1).eq_or_lt with h2 | h2
          · rw [← h2]
            linarith
          · have h3 := chain_near h hX hQ ht hmin (y := (j, b)) hu hk hub h2
            have h4 := ex_le h (X := X) u.1
            refine le_trans ?_ h3
            nlinarith
        · have h2 := chain_far h hX hQ ht hmin (y := (j, b)) hu hk hub hku hc0 hcA
          refine le_trans ?_ h2
          have h3 := mul_le_mul_of_nonneg_left (le_max_left (ex G d X k - e) 0) hc0
          linarith
      · rw [cr, if_neg h1]
        linarith
  have total : d * (f - 1 + c * g + e * (1 - c * (2 - f))) ≤ d * (1 + e + t) * w := by
    have h1 : ∑ b ∈ Y, (ψ b - c * e * (if bl G X (j, b) = ∅ then 0 else 1)) ≤
        (#Y + d * t) * w := by
      refine (sum_le_sum low).trans ((sum_pot_update_le hQ hs Y j).trans ?_)
      gcongr
      exact pot_erase_le hQ hs j
    have h2 : ∑ b, ψ b - deg G u j ≤ ∑ b ∈ Y, ψ b := by
      have h3 := sum_filter_add_sum_filter_not univ (fun b ↦ ¬ G.Adj u (j, b)) ψ
      have h4 : ∑ b with ¬ ¬ G.Adj u (j, b), ψ b ≤ deg G u j := by
        refine (sum_le_sum fun b _ ↦ hψ1 b).trans ?_
        simp [deg]
      change ∑ b ∈ Y, ψ b + _ = _ at h3
      linarith
    have h3 : ∑ b ∈ Y, (if bl G X (j, b) = ∅ then (0 : ℝ) else 1) ≤ d * (2 - f) := by
      rw [hf, ← sum_blocked h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> norm_num
    rw [sum_sub_distrib, ← mul_sum] at h1
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc0 he0)
    rw [hψs, ← hde] at h2
    rw [hY] at h1
    linarith
  have total' : f - 1 + c * g + e * (1 - c * (2 - f)) ≤ (1 + e + t) * w := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  rcases le_total (f - 1 + c * g) 0 with hn | hn
  · rw [max_eq_right hn, mul_zero]
    exact hw
  · rw [max_eq_left hn]
    have h1 : c * g ≤ c * (2 - f) := mul_le_mul_of_nonneg_left (hm_le h j) hc0
    have h2 : A * (f - 1 + c * (2 - f)) ≤ 1 - c * (2 - f) := by
      have a1 := mul_nonneg (sub_nonneg.2 (fm_nonneg h (X := X) j)) (sub_nonneg.2 hA2)
      have f0 := fm_nonneg h (X := X) j
      have f2 := fm_le h (X := X) j
      rw [← hf] at f0 f2
      have a2 : 0 ≤ (2 - f) * (1 - 2 * c) * (1 + A) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have a3 : 0 ≤ f * (1 - A) := mul_nonneg f0 (by linarith)
      nlinarith
    have h3 : A * (f - 1 + c * g) ≤ 1 - c * (2 - f) :=
      (mul_le_mul_of_nonneg_left (by linarith) hA0.le).trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 he0
    have h5 : (1 + e + t) * (A * (f - 1 + c * g)) = f - 1 + c * g + e * (A * (f - 1 + c * g)) := by
      calc
        _ = A * (1 + t) * (f - 1 + c * g) + e * (A * (f - 1 + c * g)) := by ring
        _ = _ := by rw [hA1, one_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + e + t)
    linarith

/-- Two blockers with many free labels: change both rows. -/
theorem fork_pair {u : ι × κ} {j k : ι} (hjk : j ≠ k) (hu : bl G X u = {j, k})
    (hS : 1 < ex G d X j + ex G d X k) :
    ex G d X j + ex G d X k - 1 ≤
      (1 + 8 * t + 2 * t ^ 2) * pot Q (d * t) univ (update X u.1 u.2) := by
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
  -- the number of pairs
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
  have hfree (i : ι) (hi : 0 < ex G d X i) : (free G X i : ℝ) = d * (1 + ex G d X i) := by
    have h1 : 0 < fm G d X i - 1 := by
      by_contra hn
      rw [ex, max_eq_right (by linarith)] at hi
      exact lt_irrefl _ hi
    rw [ex, max_eq_left h1.le, fm]
    field_simp
    ring
  have xj := ex_le h (X := X) j
  have xk := ex_le h (X := X) k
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
  have hp : d ^ 2 * (ex G d X j + ex G d X k - 1) / 2 ≤ p := by
    set S := ex G d X j + ex G d X k
    have hy := hcard Y
    have hz := hcard Z0
    clear_value S p
    generalize (#Y : ℝ) = y at *
    generalize (#Z0 : ℝ) = z at *
    have aux {y z : ℝ} (hyz : y ≤ z) (hz : z ≤ 2 * d) (hsum : d * (1 + S) ≤ y + z)
        (h1 : y * (z - d) ≤ p) : d ^ 2 * (S - 1) / 2 ≤ p := by
      have hzd : d ≤ z := by nlinarith
      have h2 : (d * (1 + S) - z) * (z - d) ≤ y * (z - d) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : 0 ≤ (2 * z - d * (1 + S)) * (2 * d - z) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ d * (S - 1) * (z - d) := by
        have : 0 ≤ S - 1 := by linarith
        have : 0 ≤ z - d := by linarith
        positivity
      nlinarith
    rcases le_total y z with hyz | hyz
    · exact aux hyz hz hsum hp1
    · exact aux hyz hy (by linarith) hp2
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
      (∑ b, W b + d * t * (2 * d + d * t)) * w := by
    refine (sum_mul_pot_update_le hQ hs (C := 2 * d + d * t) W (fun b ↦ ?_) j).trans ?_
    · simp only [W]
      split_ifs
      · linarith [hcard (Z b)]
      · positivity
    · have hW : 0 ≤ ∑ b, W b := sum_nonneg fun b _ ↦ by
        simp only [W]
        split_ifs <;> positivity
      gcongr
      exact pot_erase_le hQ hs j
  have h3 : ∑ b, W b ≤ p + 2 * d * (d * t) := by
    simp only [W, sum_ite_mem, univ_inter, sum_add_distrib, sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hcard Y) hs
    linarith
  have h4 : p ≤ (p + d ^ 2 * (4 * t + t ^ 2)) * w := by
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ hw)
    linarith
  set S := ex G d X j + ex G d X k
  rcases le_total 1 w with hw1 | hw1
  · nlinarith [sq_nonneg t]
  · have h5 : d ^ 2 * (S - 1) / 2 * (1 - w) ≤ p * (1 - w) :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    have h6 : d ^ 2 * (S - 1) / 2 * (1 - w) ≤ d ^ 2 * ((4 * t + t ^ 2) * w) := by linarith
    have h7 : (S - 1) / 2 * (1 - w) ≤ (4 * t + t ^ 2) * w := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < d ^ 2)
      linarith
    have h8 : (S - 1) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) hw
    linarith

end

end Potential
