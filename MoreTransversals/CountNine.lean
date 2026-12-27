module

public import MoreTransversals.Assembly
public import MoreTransversals.PaletteNine

@[expose] public section

/-!
# The count with the palettes of `ConstantNine`

Under the rule for three helpers the base is `d / 6.701`, up to the factor two.
-/

namespace Potential

open Finset
open ConstantTen (Closed)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

theorem count_nine (h : Closed G d F) (hN : 5000 ≤ Fintype.card ι) (hF : F.Nonempty)
    (three : ∀ X, ∀ s : ℝ, 0 ≤ s → 4 * Fintype.card ι * d * pot (ind F) s univ X ≤
      (5 * d + 37 / 3 * s) * ∑ i, pot (ind F) s (univ.erase i) X) :
    (d : ℝ) ^ Fintype.card ι ≤ 2 * (6.701 ^ Fintype.card ι * #F) := by
  have hd := h.d_pos
  refine count_of_start h (by omega) (t := 1 / 493) (c := 14801 / 6250)
    (M := 134951 / 100000 * (1 + 128.41 / 493)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) three (by norm_num) ?_ (by norm_num)
  obtain ⟨X, hX, h1⟩ := start h hN hF ind_nonneg (by positivity : (0 : ℝ) ≤ d * (1 / 493))
  refine ⟨X, hX, h1.trans ?_⟩
  have e : (d * (1 / 493) * (128.41 / d) : ℝ) = 128.41 / 493 := by field_simp
  have h2 : (11 : ℝ) ^ (Fintype.card ι / 8 : ℝ) ≤ (134951 / 100000) ^ Fintype.card ι := by
    have h3 : (11 : ℝ) ^ (Fintype.card ι / 8 : ℝ) = (11 ^ (1 / 8 : ℝ)) ^ Fintype.card ι := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h3]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 8 ≠ 0)).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e, sum_ind, mul_pow, mul_assoc, mul_assoc]
  gcongr

end Potential
