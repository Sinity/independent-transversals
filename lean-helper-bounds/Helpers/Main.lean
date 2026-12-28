import Helpers.Bridge
import Helpers.RootE

/-!
# At least `(d / 4.71) ^ n` members in every closed family

The deadline start with conditioning on the number of early labels, the rule with three helpers
below `t = 0.0598`, the bounds with two helpers from there on, and the certified integral.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed)
open Potential

/-- `early_mean` without the normalisation. -/
theorem early_pot {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {X : ι → κ}
    {Q : (ι → κ) → ℝ} {t : ℝ} (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) (ht : 0 ≤ t)
    (ht1 : t ≤ 3 / 50) (h0 : 0 < pot Q (d * t) univ X)
    (hmin : ∀ Y ∈ F, pot Q (d * t) univ X ≤ pot Q (d * t) univ Y) :
    Fintype.card ι * (4 / (5 + 10 * t)) * pot Q (d * t) univ X ≤
      ∑ i, pot Q (d * t) (univ.erase i) X := by
  set m := pot Q (d * t) univ X with hm
  have h1 := early_mean (Q := fun τ ↦ m⁻¹ * Q τ) h hX
    (fun τ ↦ mul_nonneg (inv_nonneg.2 h0.le) (hQ τ)) ht ht1
    (by rw [pot_smul, ← hm, inv_mul_cancel₀ h0.ne']) fun Y hY ↦ by
      rw [pot_smul, ← div_eq_inv_mul, one_le_div h0]
      exact hmin Y hY
  simp only [pot_smul, ← mul_sum] at h1
  have h2 : 0 < 5 + 10 * t := by linarith
  rw [show (Fintype.card ι : ℝ) * (4 / (5 + 10 * t)) * m =
    4 * Fintype.card ι * m / (5 + 10 * t) by ring, div_le_iff₀ h2]
  have h3 := mul_le_mul_of_nonneg_right h1 h0.le
  refine h3.trans (le_of_eq ?_)
  field_simp

theorem count_471 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
    (h : Closed G d F) (hF : F.Nonempty) (hn : 1 ≤ Fintype.card ι) :
    ((d : ℝ) / 4.71) ^ Fintype.card ι < #F := by
  have hd := h.d_pos
  have : Nonempty F := hF.to_subtype
  have hJ : #(univ : Finset ι) ≠ 0 := by rw [card_univ]; omega
  have H := inputs (g := Integral.g) h hF fun t ht X hX h0 hmin ↦ by
    have t0 : 0 < t := lt_of_lt_of_le (by norm_num [Integral.startZ]) ht
    rcases lt_or_ge t (299 / 5000) with c | c
    · rw [Integral.g_early c]
      exact early_pot h hX ind_nonneg t0.le (by linarith) h0 hmin
    · exact rows_rule h hX ind_nonneg t0 (fun R H ↦ H.mean_profile c) h0 hmin
  have h2 := Integral.count_lt Integral.cert_main hJ hd H
  rw [card_univ, Fintype.card_coe] at h2
  norm_num at h2 ⊢
  exact h2

open scoped Classical in
/-- **At least `(d / 4.71) ^ n` members in every closed family.** There are `n` rows of `2 * d`
labels, and every label has at most `d` neighbours. `F` is a nonempty family of independent
transversals in which a label without neighbours among the other chosen labels may always be
written into its row. -/
theorem closed_count_471 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F) :
    ((d : ℝ) / 4.71) ^ n < #F := by
  simpa only [Fintype.card_fin] using
    count_471 (Potential.closed_cross hd G hdeg F hind hmove) hF (by simpa using hn)

open scoped Classical in
/-- More than `(d / 4.71) ^ n` independent transversals. -/
theorem uniform_count_471 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d))) (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 4.71) ^ n <
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  refine closed_count_471 hn hd G hdeg _ (Potential.nonempty_all hd G hdeg)
    (fun f hf ↦ (mem_filter.1 hf).2) fun f hf i a ha ↦ mem_filter.2 ⟨mem_univ _, fun j k hjk e ↦ ?_⟩
  have h1 := (mem_filter.1 hf).2
  by_cases hj : j = i
  · subst hj
    rw [update_self, update_of_ne hjk.symm] at e
    exact ha k hjk.symm e
  · rw [update_of_ne hj] at e
    by_cases hk : k = i
    · subst hk
      rw [update_self] at e
      exact ha j hj e.symm
    · rw [update_of_ne hk] at e
      exact h1 j k hjk e

end Helpers
