module

public import WeakLinks.Clean.Gain
import WeakLinks.Clean.Colouring
import WeakLinks.Clean.Last
import WeakLinks.Clean.LevelSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of a clean sample

The induction over the batches gives a lower bound that depends on the colouring. We average it over
the cyclic shifts of one balanced colouring, so that every block has every colour once.
-/

public noncomputable section

open Finset Real ProductLaw
open scoped Classical

namespace WeakLinks.Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} {X : Sample B V m} {k K : ℕ}
  {U η ζ : ℝ} {col : B → ℕ}

/-- What a block of colour `l` contributes in the induction, with all errors. -/
private def share (X : Sample B V m) (k K : ℕ) (U η ζ : ℝ) (l : ℕ) (β : B) : ℝ :=
  X.mainTerm η K l β - gainError k K U η (1 / K) (lastCost k U) -
    ζ * (U + 1 - (X.mainTerm η K l β - gainError k K U η (1 / K) (lastCost k U)))

/-- The induction over the batches, from the last one to the first. -/
private theorem exp_value_le (hX : X.Clean k U η) (hU : 0 ≤ U) (hcol : X.Balanced col K η)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hlt : ∀ β, col β < K) (hK : lastBound k ≤ K) (hK2 : 2 ≤ K)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hm : Large k K m U η ζ) (i : ℕ) (hi : i ≤ K) :
    ∀ O M, X.Inv col (K - i) O M k K η →
      exp (value col (fun β ↦ share X k K U η ζ (col β) β) (lastCost k U)
        (i * (ζ * Fintype.card B)) (K - i) O) ≤ X.weight O M := by
  induction i with
  | zero =>
    intro O M h
    refine le_trans (le_of_eq ?_) (h.exp_le_weight hX hη hη' hm.pos hlt hK (by lia))
    have h1 : ({β | K - 0 ≤ col β} : Finset B) = ∅ :=
      filter_eq_empty_iff.mpr fun β _ h ↦ absurd (hlt β) (not_lt.mpr h)
    have h2 : ({β ∈ O | col β < K - 0} : Finset B) = O := filter_true_of_mem fun β _ ↦ hlt β
    rw [value, h1, h2, sum_empty]
    simp
  | succ i ih =>
    intro O M h
    have hj : K - (i + 1) < K := by lia
    have hj' : K - (i + 1) + 1 = K - i := by lia
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hq : (0 : ℝ) < 1 / K := by positivity
    have hq1 : (1 : ℝ) / K < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    obtain ⟨E, hE1, hE2, hE3⟩ := h.exists_good hX hcol hη hη' hj hlt hζ hζ1 hm
    have hr : ((i + 1 : ℕ) : ℝ) * (ζ * Fintype.card B) =
        i * (ζ * Fintype.card B) + ζ * Fintype.card B := by
      push_cast
      ring
    rw [hr]
    refine X.exp_value_le_weight hm.pos (h.isLaws_pick hη hη' hj.le hm.pos)
      (fun β hβ ↦ h.mem_open β hβ.ge) hq hq1 hE2 (fun β hβ ↦ ?_) fun x hx ↦ ?_
    · have h1 := h.gain_le hX hcol hη hη' hj hm.pos hq hq1 (lastCost_nonneg (k := k) hU) hζ.le hβ
        (hE3 β)
      simp only [share, hβ]
      exact h1
    · have h1 := hE1 x hx
      rw [hj'] at h1 ⊢
      exact ih (by lia) _ _ h1

private theorem inv_zero : X.Inv col 0 univ (fun _ ↦ 1) k K η := by
  have h1 : level η K 0 = 1 := by simp [level]
  refine ⟨fun β _ ↦ mem_univ β, fun _ ↦ zero_le_one, fun p ↦ ?_, fun _ ↦ .inr le_rfl,
    fun β i ↦ ?_, fun p l _ ↦ ?_, fun p l hl ↦ absurd hl (Nat.not_lt_zero l)⟩
  · rw [h1, one_rpow]
  · simp [mass]
  · simp

private theorem exp_sum_share_le (hX : X.Clean k U η) (hU : 0 ≤ U) (hcol : X.Balanced col K η)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hlt : ∀ β, col β < K) (hK : lastBound k ≤ K) (hK2 : 2 ≤ K)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hm : Large k K m U η ζ) :
    exp (∑ β, (share X k K U η ζ (col β) β - K * ζ)) ≤ X.weight univ fun _ ↦ 1 := by
  have h1 := exp_value_le hX hU hcol hη hη' hlt hK hK2 hζ hζ1 hm K le_rfl univ (fun _ ↦ 1)
    (by rw [Nat.sub_self]; exact inv_zero)
  refine le_trans (le_of_eq (congrArg exp ?_)) h1
  rw [Nat.sub_self, value, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp
  ring

/-- The errors that depend on the number of colours become small. -/
private theorem exists_colours (k : ℕ) {U ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 2 ≤ K ∧ lastBound k ≤ K ∧
    2 * k / K * (lastCost k U - log (1 / K) + (U + 1)) - log (1 - 1 / K) ≤ ε := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have h2 : Filter.Tendsto (fun x : ℝ ↦ log x / x) Filter.atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Filter.Tendsto (fun x : ℝ ↦ log (1 - x⁻¹)) Filter.atTop (nhds (log (1 - 0))) :=
    ((tendsto_const_nhds.sub h1).log (by norm_num))
  have h4 := ((h1.const_mul (2 * k * (lastCost k U + (U + 1)))).add
    (h2.const_mul (2 * k : ℝ))).sub h3
  rw [sub_zero, log_one, mul_zero, mul_zero, add_zero, sub_zero] at h4
  obtain ⟨K, h5, h6⟩ := (((h4.comp tendsto_natCast_atTop_atTop).eventually_le_const hε).and
    (Filter.eventually_ge_atTop (max 2 (lastBound k)))).exists
  refine ⟨K, (le_max_left _ _).trans h6, (le_max_right _ _).trans h6, le_trans (le_of_eq ?_) h5⟩
  simp only [Function.comp_apply, one_div, log_inv]
  ring

/-- **The weight of a clean sample.** -/
theorem exists_exp_le_weight (k : ℕ) {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (B V : Type) [Fintype B] [Fintype V]
      (X : Sample B V m), X.Clean k U η →
        exp (∑ β, (mean X.u β - (1 - log 2) * mean X.load β - ε)) ≤ X.weight univ fun _ ↦ 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set η := min (1 / 18) (ε / (4 * (8 + 2 * U + 22 * k))) with hηdef
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 18 := min_le_left _ _
  have hηε : η * (8 + 2 * U + 22 * k) ≤ ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 18) (ε / (4 * (8 + 2 * U + 22 * k))))
      (by positivity : 0 ≤ 8 + 2 * U + 22 * k)
    refine h1.trans_eq ?_
    field_simp
  obtain ⟨K, hK2, hKl, hKε⟩ := exists_colours k (U := U) (ε := ε / 4) (by positivity)
  have hK0 : 0 < K := by lia
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  set e := gainError k K U η (1 / K) (lastCost k U) with he
  have heε : e + 6 * η * k ≤ ε / 2 := by
    rw [he, gainError]
    linarith
  set ζ := min 1 (ε / (4 * (2 * U + 1 + 2 * k + ε + K))) with hζdef
  have hζ : 0 < ζ := by positivity
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  have hζε : ζ * (2 * U + 1 + 2 * k + ε + K) ≤ ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (4 * (2 * U + 1 + 2 * k + ε + K))))
      (by positivity : 0 ≤ 2 * U + 1 + 2 * k + ε + K)
    refine h1.trans_eq ?_
    field_simp
  obtain ⟨m₁, h1⟩ := exists_large k hK0 hU hη hζ
  obtain ⟨m₂, h2⟩ := exists_balanced k hK0 hη hη'
  refine ⟨η, hη, max m₁ m₂, fun m hm B V _ _ X hX ↦ ?_⟩
  have hlarge := h1 m ((le_max_left _ _).trans hm)
  have hm0 := hlarge.pos
  obtain ⟨c, hc⟩ := h2 m ((le_max_right _ _).trans hm) B V X U hX
  have : NeZero K := ⟨hK0.ne'⟩
  -- One bound for each shift of the colouring.
  have shift : ∀ s : Fin K, exp (∑ β, (share X k K U η ζ (c β + s : Fin K) β - K * ζ)) ≤
      X.weight univ fun _ ↦ 1 := by
    intro s
    refine exp_sum_share_le (col := fun β ↦ (c β + s : Fin K)) hX hU (fun p l ↦ ?_) hη.le hη'
      (fun β ↦ (c β + s).isLt) hKl hK2 hζ hζ1 hlarge
    by_cases hl : l < K
    · refine le_trans (Nat.cast_le.mpr (card_le_card fun z hz ↦ ?_)) (hc p (⟨l, hl⟩ - s))
      obtain ⟨hz1, hz2⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, hz1, eq_sub_of_add_eq (Fin.ext hz2)⟩
    · have h3 : X.nbrs (fun β ↦ (c β + s : Fin K)) l p = ∅ :=
        filter_eq_empty_iff.mpr fun z _ hz ↦ hl (hz.2 ▸ (c (X.home z).1 + s).isLt)
      rw [h3, card_empty, Nat.cast_zero]
      have := hX.θ_nonneg p
      positivity
  have hpos : 0 < X.weight univ fun _ ↦ 1 := (exp_pos _).trans_le (shift 0)
  rw [← le_log_iff_exp_le hpos]
  have h4 : ∑ s : Fin K, ∑ β, (share X k K U η ζ (c β + s : Fin K) β - K * ζ) ≤
      K * log (X.weight univ fun _ ↦ 1) := by
    refine (sum_le_card_nsmul _ _ _ fun s _ ↦ (le_log_iff_exp_le hpos).mpr (shift s)).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm] at h4
  refine le_of_mul_le_mul_left (le_trans ?_ h4) hK'
  rw [mul_sum]
  refine sum_le_sum fun β _ ↦ ?_
  -- The average over the shifts for one block.
  have hu := abs_le.mp (abs_mean_le hm0 hX.abs_u_le β)
  have hθ0 : 0 ≤ mean X.load β :=
    div_nonneg (sum_nonneg fun t _ ↦ hX.load_nonneg _) (Nat.cast_nonneg m)
  have hθ1 := (abs_le.mp (abs_mean_le hm0
    (fun c ↦ (abs_of_nonneg (hX.load_nonneg c)).trans_le (hX.load_le c)) β)).2
  have h5 : ∀ s : Fin K, mean X.u β - 3 * ε / 4 + 6 * η * k +
      mean X.load β * log (level η K (c β + s : Fin K)) ≤
        share X k K U η ζ (c β + s : Fin K) β - K * ζ := by
    intro s
    have hl := one_third_le_level hη.le hη' (c β + s).isLt.le
    have h6 : -2 ≤ log (level η K (c β + s : Fin K)) := by
      have h7 := one_sub_inv_le_log_of_pos (show 0 < level η K (c β + s : Fin K) by linarith)
      have h8 := inv_anti₀ (by norm_num) hl
      norm_num at h8
      linarith
    have h7 : -(U + 2 * k) ≤ X.mainTerm η K (c β + s : Fin K) β := by
      unfold mainTerm
      nlinarith
    have h8 : ζ * (U + 1 - (X.mainTerm η K (c β + s : Fin K) β - e)) ≤
        ζ * (2 * U + 1 + 2 * k + ε) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hη.le hk]) hζ.le
    rw [share, ← he]
    have h9 : X.mainTerm η K (c β + s : Fin K) β =
        mean X.u β + mean X.load β * log (level η K (c β + s : Fin K)) := rfl
    linarith
  refine le_trans ?_ (sum_le_sum fun s _ ↦ h5 s)
  have h6 : ∑ s : Fin K, log (level η K (c β + s : Fin K)) = ∑ j ∈ range K, log (level η K j) := by
    rw [← Fin.sum_univ_eq_sum_range fun j ↦ log (level η K j)]
    exact Equiv.sum_comp (Equiv.addLeft (c β)) fun s : Fin K ↦ log (level η K s)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, h6]
  have h7 := le_sum_log_level hη.le hη' hK0
  rw [le_div_iff₀ hK'] at h7
  have h8 := mul_le_mul_of_nonneg_left h7 hθ0
  have h9 : mean X.load β * (6 * η * K) ≤ k * (6 * η * K) :=
    mul_le_mul_of_nonneg_right hθ1 (by positivity)
  nlinarith

end WeakLinks.Sample
