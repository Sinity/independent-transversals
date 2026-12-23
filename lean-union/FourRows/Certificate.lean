import FourRows.Data.Part5
import Rows.Equality

/-!
# The certificate for four rows

The comparison has 6 parts, `part0` to `part5`. Every part imports the one before, only to save
memory: so Lake checks one part at a time.

* `identity`: all terms together have mean zero.
* `le_mean`: the lower bound for the mean of `goalPoly 4`.
* `mass_eq`: if the bound is attained, all conflict masses are `1 / 4`.
-/

open Rows

namespace FourRows

variable {V : Type*} [Fintype V] (G : ConflictGraph 4 V)

/-- **The identity.** All terms together have mean zero. -/
theorem identity : block0.total G + block1.total G + block2.total G + block3.total G +
    meanSum G (headTerms 4 3 32 scale slack) + meanSum G (densities.map Density.poly) = 0 := by
  have p {l W v s} (h : frame.check l W v s = true) := Frame.collected G frame_valid h
  have := (((((p part0).append (p part1)).append (p part2)).append (p part3)).append
    (p part4)).append (p part5) |>.eq_zero (by decide +kernel) (by decide +kernel)
  simp only [meanSum_append] at this
  exact this

/-- The squares are at most the distance to the bound. -/
lemma total_blocks_le : block0.total G + block1.total G + block2.total G + block3.total G ≤
    scale * (G.mean (eval G (goalPoly 4)) - ((3 : ℕ) / (32 : ℕ) : ℝ) * G.mean fun _ ↦ 1) :=
  le_distance (n := 2) G (by norm_num) (by decide +kernel) (identity G)

/-- **The bound for the mean.** -/
theorem le_mean : ((3 : ℕ) / (32 : ℕ) : ℝ) * G.mean (fun _ ↦ 1) ≤ G.mean (eval G (goalPoly 4)) := by
  have h := total_blocks_le G
  have h0 := Block.total_nonneg G block0_valid
  have h1 := Block.total_nonneg G block1_valid
  have h2 := Block.total_nonneg G block2_valid
  have h3 := Block.total_nonneg G block3_valid
  have hs : (0 : ℝ) < scale := by
    have : 0 < scale := by decide +kernel
    exact_mod_cast this
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) hs)

/-- If the bound is attained, all conflict masses are `1 / 4`. -/
theorem mass_eq (eq : G.mean (eval G (goalPoly 4)) = ((3 : ℕ) / (32 : ℕ) : ℝ) * G.mean fun _ ↦ 1)
    (v : V) (hv : 0 < G.weight v) (r : Fin 4) (hr : r ≠ G.row v) :
    ∑ t, G.prob r t * G.c v t = 1 / (4 : ℕ) := by
  have h := total_blocks_le G
  rw [eq, sub_self, mul_zero] at h
  have h0 := Block.total_nonneg G block0_valid
  have h1 := Block.total_nonneg G block1_valid
  have h2 := Block.total_nonneg G block2_valid
  have zero := le_antisymm (by linarith) (Block.total_nonneg G block3_valid)
  exact G.sum_prob_mul_c_eq (m := 3) (k := 1) block3_valid zero (by norm_num) (by norm_num) rfl
    rfl rfl (by decide +kernel) hv hr

end FourRows
