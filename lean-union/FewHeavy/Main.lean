module

public import FewHeavy.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The theorem for graphs

Rows of equal size under the union condition, with a bound for the number of labels that have many
conflicts, in whichever rows they are.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)] {r : ℕ}
  (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
  (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
    {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r)

include size union

/-- With at most `h r` labels that have more than `(1 - c) r` conflicts, there are at least
`(c r / (50 (7 + 2 L))) ^ n (10 ^ 5 n ^ 2 (1 + log n)) ^ (-(5 h / (2 c) + 2))` independent
transversals, where `L = log (1 / c)`. -/
theorem le_count_of_few_heavy {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {h : ℝ}
    (heavy : ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤ h * r) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ Fintype.card R *
      (10 ^ 5 * Fintype.card R ^ 2 * (1 + Real.log (Fintype.card R))) ^ (-(5 * h / (2 * c) + 2)) ≤
      ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) := by
  have := fun s ↦ Fintype.ofFinite (L s)
  rcases isEmpty_or_nonempty R with hR | hR
  · have : {x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩} = Set.univ :=
      Set.eq_univ_of_forall fun x s ↦ isEmptyElim s
    rw [this, Set.ncard_univ, Fintype.card_eq_zero]
    simpa using Real.zero_rpow_le_one _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, mul_zero, zero_div, zero_pow Fintype.card_ne_zero, zero_mul]
    positivity
  have hJ := joint_of_union size G union hr
  have hr' := hJ.r_pos
  set H : Finset (Σ s, L s) := {v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard} with hH
  rw [← coe_filter_univ, ← hH, Set.ncard_coe_finset] at heavy
  set n := Fintype.card R with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  -- the exact number of heavy labels
  set g : ℝ := #H / r with hg
  have hg0 : 0 ≤ g := by positivity
  have hgH : (#H : ℝ) = g * r := (div_mul_cancel₀ _ hr'.ne').symm
  have hgn : g ≤ n := by
    rw [hg, div_le_iff₀ hr', mul_comm, ← hJ.card_eq]
    exact Nat.cast_le.mpr (card_le_univ H)
  have hgh : g ≤ h := (div_le_iff₀ hr').mpr heavy
  have hgc : g ≤ g / c := le_div_self hg0 hc hc1
  have hcount := hJ.count_light (H := H) hc hc1 (fun v hv ↦ by
    rw [card_filter_conflicts]
    by_contra hcon
    exact hv (mem_filter.mpr ⟨mem_univ _, not_le.mp hcon⟩)) hg0 hgH.le hgn
    (b₀ := ⌊3 / 2 * g + 1⌋₊) (b := ⌊3 / 2 * g + 1⌋₊ + ⌈g / c⌉₊) (Nat.lt_floor_add_one _)
    (by push_cast; gcongr; exact Nat.le_ceil _)
  rw [← hn] at hcount
  set b := ⌊3 / 2 * g + 1⌋₊ + ⌈g / c⌉₊ with hb
  have hbh : (b : ℝ) ≤ 5 * h / (2 * c) + 2 := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ 3 / 2 * g + 1)
    have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ g / c)).le
    have h3 : g / c ≤ h / c := by gcongr
    have h4 : 5 * h / (2 * c) = 5 / 2 * (h / c) := by ring
    rw [hb, h4]; push_cast; linarith
  set B : ℝ := 10 ^ 5 * n ^ 2 * (1 + Real.log n) with hB
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hKB : 6 * sampleRate n ≤ B := by
    have : 0 ≤ (n : ℝ) ^ 2 * (1 + Real.log n) := by positivity
    rw [hB, sampleRate]; linarith
  have hK : 0 ≤ sampleRate n := by rw [sampleRate]; positivity
  have hB1 : 1 ≤ B := by linarith [le_sampleRate hn0]
  have hB0 : 0 < B := by linarith
  rw [Real.rpow_neg hB0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hcount
    _ ≤ B ^ b * ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) := by
        gcongr
        exact card_full_le_ncard G
    _ ≤ B ^ (5 * h / (2 * c) + 2) * _ := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB1 hbh
    _ = _ := mul_comm _ _

end ShortRows

/-- For fixed `c` and `η` there are at least `(c' r) ^ n` independent transversals if at most
`η n r / (1 + log n)` labels have more than `(1 - c) r` conflicts. -/
theorem ShortRows.exists_pow_le_count_of_few_heavy {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 ≤ η) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)] {r : ℕ},
      (∀ s, Nat.card (L s) = r) → ∀ G : SimpleGraph (Σ s, L s),
      (∀ u v, u.1 ≠ v.1 → G.Adj u v →
        {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r) →
      ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤
        η * Fintype.card R * r / (1 + Real.log (Fintype.card R)) →
      (c' * r) ^ Fintype.card R ≤
        ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) := by
  have hL : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
  refine ⟨c / (50 * (7 + 2 * Real.log (1 / c))) * Real.exp (-(30 * η / c + 24)), by positivity, ?_⟩
  intro R _ L _ r size G union heavy
  rcases isEmpty_or_nonempty R with hR | hR
  · have : {x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩} = Set.univ :=
      Set.eq_univ_of_forall fun x s ↦ isEmptyElim s
    rw [this, Set.ncard_univ, Fintype.card_eq_zero]
    simp
  set n := Fintype.card R with hn
  have key := le_count_of_few_heavy size G union hc hc1
    (h := η * n / (1 + Real.log n)) (heavy.trans (le_of_eq (by ring)))
  rw [← hn] at key
  refine le_trans ?_ key
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := R)
  have hn' : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog' : 1 + Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn']
  set B : ℝ := 10 ^ 5 * n ^ 2 * (1 + Real.log n) with hB
  set E := 5 * (η * n / (1 + Real.log n)) / (2 * c) + 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hB0 : 0 < B := by positivity
  have hBexp : B ≤ Real.exp (12 * (1 + Real.log n)) := by
    have h1 : (10 : ℝ) ^ 5 ≤ Real.exp 1 ^ 12 := by
      calc (10 : ℝ) ^ 5 ≤ 2.7 ^ 12 := by norm_num
        _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp (12 * (1 + Real.log n)) = Real.exp 1 ^ 12 * n ^ 12 := by
      rw [← Real.exp_log (pow_pos hn' 12), Real.log_pow, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [h2]
    calc B ≤ 10 ^ 5 * n ^ 2 * n := by rw [hB]; gcongr
      _ = 10 ^ 5 * n ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hBE : B ^ E ≤ Real.exp ((30 * η / c + 24) * n) := by
    calc B ^ E ≤ Real.exp (12 * (1 + Real.log n)) ^ E := by gcongr
      _ = Real.exp (12 * (1 + Real.log n) * E) := (Real.exp_mul _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : 12 * (1 + Real.log n) * E = 30 * η / c * n + 24 * (1 + Real.log n) := by
            rw [hE]; field_simp; ring
          rw [this]; linarith
  have e : c / (50 * (7 + 2 * Real.log (1 / c))) * Real.exp (-(30 * η / c + 24)) * r =
      c * r / (50 * (7 + 2 * Real.log (1 / c))) * Real.exp (-(30 * η / c + 24)) := by ring
  rw [e, mul_pow, ← Real.exp_natCast_mul, Real.rpow_neg hB0.le]
  gcongr
  rw [show (n : ℝ) * -(30 * η / c + 24) = -((30 * η / c + 24) * n) by ring, Real.exp_neg]
  gcongr
