import Pointwise.Numbers
import Pointwise.Last
import Pointwise.Halving

/-!
# All rounds (Proposition 2.7)

`T = K N` rounds with `ε = 1 / N`, then the last step. The bound for `m` given labels has the form
`D / (L g) * (A g / D) ^ m`, and `u g ≤ (1 + 2 κ') ln (1 + u) + small` in every round, where
`u = (1 - ε) ^ i`. At the start `u = 1`.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

section
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

lemma Sol.mono {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {K K' : ℕ → ℝ} {e e' : ℝ}
    {P : Law (ι → α)} (h : Sol G Λ K e P) (hK : ∀ m, 1 ≤ m → K m ≤ K' m) (he : e ≤ e') :
    Sol G Λ K' e' P where
  mem := h.mem
  legal := h.legal
  up S z hS hz := (h.up S z hS hz).trans (hK _ hS.card_pos)
  low r a ha := (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (h.low r a ha)

lemma Inv.mono {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {L U D s D' : ℝ}
    (h : Inv G L U D s Λ) (hD : D ≤ D') : Inv G L U D' s Λ :=
  ⟨h.low, h.up, fun u => (h.deg u).trans hD, h.loc⟩

/-- Every state with lists of length at least `L` and degrees at most `D'` has a law with the
bounds given by `g`, `A` and `e`. -/
def Cl (G : SimpleGraph (ι × α)) (D s L D' g A e : ℝ) : Prop :=
  ∀ Λ, Inv G L (3 * D) D' s Λ → ∃ P, Sol G Λ (fun m => D / (L * g) * (A * g / D) ^ m) e P

lemma Cl.step [Nonempty α] {G : SimpleGraph (ι × α)} {ε D s L D' g A e : ℝ}
    (hrow : ∀ r a b, ¬ G.Adj (r, a) (r, b)) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) (D1 : 1 ≤ D)
    (LD : D / 2 ≤ L) (LU : L ≤ 3 * D) (DL : D' ≤ L) (D0 : 0 ≤ D') (s1 : 1 ≤ s) (sε : s ≤ ε * L)
    (small : 100 * D ^ 3 * Real.exp (-(ε ^ 4 * D / s)) ≤ ε ^ 2) (hg : D / L ≤ g) (A1 : 1 ≤ A)
    (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (H : Cl G D s (L - ε * D' - 400 * ε ^ 2 * D) ((1 - ε) * D' + 400 * ε ^ 2 * D) g A e) :
    Cl G D s L D' (ε * (D / L) + (1 - ε) * g) ((1 + 1000 * ε ^ 2) * A) (e + 1000 * ε ^ 2) := by
  intro Λ hΛ
  let R : Rd ι α := ⟨G, Λ, ε, D, L, D', s, hrow, hΛ, ε0, ε1, D1, LD, LU, DL, D0, s1, sε, small⟩
  have L0 := R.L0
  have hL' : R.L' = L - ε * D' - 400 * ε ^ 2 * D := by
    change L * (1 - ε * D' / L) - 400 * ε ^ 2 * D = _
    have : (L : ℝ) ≠ 0 := L0.ne'
    field_simp
  have L'0 := R.L'_pos
  have g0 : 0 < g := (div_pos (by linarith) L0).trans_le hg
  have Dp : 0 < D := by linarith
  obtain ⟨P, hP⟩ := R.step (ρ := D / (R.L' * g)) (k := A * g / D) (e := e) (by positivity)
    (by have : 0 < A := by linarith
        positivity) e0 e1 (fun Λ' h' => by
      rw [hL'] at h' ⊢
      exact H Λ' h')
  exact ⟨P, hP.mono (fun m hm => R.up_le hg A1 hm) le_rfl⟩

/-- lower bound for the lists before round `i` -/
def LL (ε D L₀ : ℝ) (i : ℕ) : ℝ := L₀ - (1 - (1 - ε) ^ i) * D - 800 * ε ^ 2 * i * D
/-- upper bound for the degrees before round `i` -/
def DD (ε D : ℝ) (i : ℕ) : ℝ := ((1 - ε) ^ i + 400 * ε) * D

lemma LL_succ (ε D L₀ : ℝ) (i : ℕ) :
    LL ε D L₀ (i + 1) = LL ε D L₀ i - ε * DD ε D i - 400 * ε ^ 2 * D := by
  unfold LL DD; push_cast; rw [pow_succ]; ring
lemma DD_succ (ε D : ℝ) (i : ℕ) : DD ε D (i + 1) = (1 - ε) * DD ε D i + 400 * ε ^ 2 * D := by
  unfold DD; rw [pow_succ]; ring

/-- one term of the Riemann sum for `ln 2` -/
lemma log_step {u ε : ℝ} (u0 : 0 < u) (ε1 : ε ≤ 1) :
    ε * u / (1 + u) ≤ Real.log (1 + u) - Real.log (1 + (1 - ε) * u) := by
  have h1 : 0 < 1 + (1 - ε) * u := by nlinarith
  have h2 : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', inv_div] at h
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

theorem rounds [Nonempty α] {G : SimpleGraph (ι × α)} {ε D s L₀ κ gT AT eT : ℝ} {T : ℕ}
    (hrow : ∀ r a b, ¬ G.Adj (r, a) (r, b)) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) (D1 : 1 ≤ D)
    (LU : L₀ ≤ 3 * D) (hL : ∀ i ≤ T, (1 + (1 - ε) ^ i - κ) * D ≤ LL ε D L₀ i) (κ0 : 0 ≤ κ)
    (κ1 : κ ≤ 1 / 4) (s1 : 1 ≤ s) (sε : s ≤ ε * (D / 2))
    (small : 100 * D ^ 3 * Real.exp (-(ε ^ 4 * D / s)) ≤ ε ^ 2) (hg : D / LL ε D L₀ T ≤ gT)
    (A1 : 1 ≤ AT) (e0 : 0 ≤ eT) (e1 : eT + 1000 * ε ^ 2 * T ≤ 1)
    (H : Cl G D s (LL ε D L₀ T) (DD ε D T) gT AT eT) (j : ℕ) (hj : j ≤ T) :
    ∃ g, D / LL ε D L₀ (T - j) ≤ g ∧ (1 - ε) ^ (T - j) * g
        ≤ (1 + 2 * κ) * Real.log (1 + (1 - ε) ^ (T - j)) + (1 - ε) ^ T * gT ∧
      Cl G D s (LL ε D L₀ (T - j)) (DD ε D (T - j)) g ((1 + 1000 * ε ^ 2) ^ j * AT)
        (eT + 1000 * ε ^ 2 * j) := by
  have D0 : 0 < D := by linarith
  have ε20 := sq_nonneg ε
  induction j with
  | zero =>
    refine ⟨gT, hg, ?_, ?_⟩
    · rw [Nat.sub_zero]
      have h1 : 0 ≤ Real.log (1 + (1 - ε) ^ T) :=
        Real.log_nonneg (by have : 0 ≤ (1 - ε) ^ T := pow_nonneg (by linarith) _
                            linarith)
      have : 0 ≤ (1 + 2 * κ) * Real.log (1 + (1 - ε) ^ T) := mul_nonneg (by linarith) h1
      linarith
    · simpa using H
  | succ j ih =>
    obtain ⟨g', h1, h2, h3⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i = T - (j + 1) := ⟨_, rfl⟩
    have hi1 : T - j = i + 1 := by omega
    rw [← hi]
    rw [hi1] at h1 h2 h3
    set u := (1 - ε) ^ i with hu
    have u0 : 0 < u := pow_pos (by linarith) _
    have u1 : u ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hu' : (1 - ε) ^ (i + 1) = (1 - ε) * u := by rw [pow_succ]; ring
    have hLi := hL i (by omega)
    rw [← hu] at hLi
    have hLi1 := hL (i + 1) (by omega)
    rw [hu'] at hLi1 h2
    set L := LL ε D L₀ i with hLdef
    have hD : DD ε D i = (u + 400 * ε) * D := rfl
    have LD : 3 / 4 * D ≤ L := by nlinarith
    have L0 : 0 < L := by linarith
    have LU' : L ≤ 3 * D := by
      have : 0 ≤ 800 * ε ^ 2 * i * D := by positivity
      have : 0 ≤ (1 - (1 - ε) ^ i) * D := mul_nonneg (by rw [← hu]; linarith) D0.le
      rw [hLdef]; unfold LL; linarith
    have hr : D / L ≤ D / LL ε D L₀ (i + 1) := by
      refine div_le_div_of_nonneg_left D0.le (by nlinarith) ?_
      rw [LL_succ, ← hLdef, hD]
      have : 0 ≤ ε * ((u + 400 * ε) * D) := by positivity
      have : 0 ≤ 400 * ε ^ 2 * D := by positivity
      linarith
    have hg' : D / L ≤ g' := hr.trans h1
    have Tj : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
    rw [LL_succ, DD_succ, ← hLdef] at h3
    have A1' : 1 ≤ (1 + 1000 * ε ^ 2) ^ j * AT :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) A1
    have step := Cl.step hrow ε0 ε1 D1 (by linarith : D / 2 ≤ L) LU'
      (by rw [hD]; nlinarith) (by rw [hD]; positivity) s1
      (sε.trans (mul_le_mul_of_nonneg_left (by linarith) ε0.le)) small hg' A1' (by positivity)
      (by nlinarith) h3
    refine ⟨ε * (D / L) + (1 - ε) * g', ?_, ?_, ?_⟩
    rotate_left 2
    · have e2 : (1 + 1000 * ε ^ 2) * ((1 + 1000 * ε ^ 2) ^ j * AT)
          = (1 + 1000 * ε ^ 2) ^ (j + 1) * AT := by rw [pow_succ]; ring
      have e3 : eT + 1000 * ε ^ 2 * j + 1000 * ε ^ 2 = eT + 1000 * ε ^ 2 * (j + 1 : ℕ) := by
        push_cast; ring
      rw [e2, e3] at step
      exact step
    · nlinarith
    · have h4 : u * (D / L) ≤ (1 + 2 * κ) * (u / (1 + u)) := by
        have h5 : D / L ≤ (1 + 2 * κ) / (1 + u) := by
          rw [div_le_div_iff₀ L0 (by linarith)]
          calc D * (1 + u) ≤ (1 + 2 * κ) * ((1 + u - κ) * D) := by
                have : 1 + u ≤ (1 + 2 * κ) * (1 + u - κ) := by nlinarith
                nlinarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hLi (by linarith)
        calc _ ≤ u * ((1 + 2 * κ) / (1 + u)) := mul_le_mul_of_nonneg_left h5 u0.le
          _ = _ := by ring
      have h5 := log_step u0 (by linarith : ε ≤ 1)
      have h6 : ε * (u * (D / L)) ≤ (1 + 2 * κ)
          * (Real.log (1 + u) - Real.log (1 + (1 - ε) * u)) := by
        calc _ ≤ ε * ((1 + 2 * κ) * (u / (1 + u))) := mul_le_mul_of_nonneg_left h4 ε0.le
          _ = (1 + 2 * κ) * (ε * u / (1 + u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)
      calc u * (ε * (D / L) + (1 - ε) * g') = ε * (u * (D / L)) + (1 - ε) * u * g' := by ring
        _ ≤ _ := by linarith
end

lemma le_cr {t D : ℝ} (D0 : 0 ≤ D) (h : t ^ 3 ≤ D) : t ≤ cr D := by
  by_contra h1
  have h2 := pow_lt_pow_left₀ (not_le.1 h1) (cr_nonneg D0) three_ne_zero
  rw [cr_pow D0] at h2
  linarith

/-- The scale from which on the local lemma works in every round. -/
lemma exists_scale {ε : ℝ} (ε0 : 0 < ε) : ∃ D₁ : ℝ, 8 ≤ D₁ ∧ ∀ D, D₁ ≤ D →
    1 ≤ 9 * cr D ^ 2 ∧ 9 * cr D ^ 2 ≤ ε * (D / 2) ∧
      100 * D ^ 3 * Real.exp (-(ε ^ 4 * D / (9 * cr D ^ 2))) ≤ ε ^ 2 := by
  have h1 : Filter.Tendsto (fun t : ℝ => 100 * (t ^ (9 : ℝ) * Real.exp (-(ε ^ 4 / 9) * t)))
      Filter.atTop (nhds (100 * 0)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 (ε ^ 4 / 9) (by positivity)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨t₀, h⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (by positivity :
    0 < ε ^ 2)))
  set t₁ := max (max t₀ 2) (18 / ε) with ht
  have a1 : t₀ ≤ t₁ := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : 2 ≤ t₁ := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : 18 / ε ≤ t₁ := le_max_right _ _
  refine ⟨t₁ ^ 3, by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) a2 3], fun D hD => ?_⟩
  have D0 : 0 ≤ D := le_trans (by positivity) hD
  have hc := le_cr D0 hD
  set t := cr D with htD
  have e : D = t ^ 3 := (cr_pow D0).symm
  have t2 : 2 ≤ t := a2.trans hc
  have tp : 0 < t := by linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h2 : 18 ≤ ε * t := by
      have := (div_le_iff₀ ε0).1 (a3.trans hc); linarith
    rw [e]; nlinarith [sq_nonneg t]
  · have h2 := (h t (a1.trans hc)).le
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    refine le_trans (le_of_eq ?_) h2
    have e1 : ε ^ 4 * t ^ 3 / (9 * t ^ 2) = ε ^ 4 / 9 * t := by field_simp
    rw [e, e1]; push_cast; ring_nf

end
end Pointwise
