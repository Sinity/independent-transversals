module

public import FiveRows.Data.Part27
public import Rows.General
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The certificate for five rows

The comparison has 28 parts, `part0` to `part27`. Every part imports the one before, only to save
memory: so Lake checks one part at a time.

* `identity`: all terms together have mean zero.
* `le_mean`: the lower bound for the mean of `goalPoly 5`.
* `add_deviation_le`: a lower bound with two more terms, for every graph.
* `mass_eq`: if the bound is attained, all conflict masses are `1 / 5`.
-/

public section

open Rows

namespace FiveRows

variable {V : Type*} [Fintype V] (G : ConflictGraph 5 V)

/-- **The identity.** All terms together have mean zero. -/
theorem identity : block0.total G + block1.total G + block2.total G + block3.total G +
    block4.total G + meanSum G (headTerms 5 24 625 scale slack) +
    meanSum G (densities.map Density.poly) = 0 := by
  have p {l W v s} (h : frame.check l W v s = true) := Frame.collected G frame_valid h
  have h0 := p part0 |>.rows (p part1) |>.rows (p part2) |>.rows (p part3) |>.rows (p part4)
    |>.rows (p part5) |>.rows (p part6)
  have h1 := p part7 |>.rows (p part8) |>.rows (p part9) |>.rows (p part10) |>.rows (p part11)
    |>.rows (p part12) |>.rows (p part13) |>.rows (p part14) |>.rows (p part15)
  have h2 := p part16 |>.rows (p part17) |>.rows (p part18) |>.rows (p part19)
  have h3 := p part20 |>.rows (p part21) |>.rows (p part22) |>.rows (p part23) |>.rows (p part24)
  have := ((((((h0.append h1).append h2).append h3).append (p part25)).append (p part26)).append
    (p part27)).eq_zero (by decide +kernel) (by decide +kernel)
  simp only [meanSum_append] at this
  exact this

/-- The squares and the slack term are at most the distance to the bound, for every graph. -/
lemma total_blocks_add_le :
    block0.total G + block1.total G + block2.total G + block3.total G +
        block4.total G + slack * G.mean (eval G (slackPoly 5)) ≤
      scale * (G.mean (eval G (goalPoly 5)) - ((24 : ℕ) / (625 : ℕ) : ℝ) * G.mean fun _ ↦ 1) :=
  add_slack_le_distance (n := 3) G (by norm_num) (by decide +kernel) (identity G)

/-- Under the union condition the squares are at most the distance to the bound. -/
lemma total_blocks_le (union : G.Union) :
    block0.total G + block1.total G + block2.total G + block3.total G +
        block4.total G ≤
      scale * (G.mean (eval G (goalPoly 5)) - ((24 : ℕ) / (625 : ℕ) : ℝ) * G.mean fun _ ↦ 1) :=
  le_distance (n := 3) G union (total_blocks_add_le G)

/-- **The bound for the mean.** -/
theorem le_mean (union : G.Union) : ((24 : ℕ) / (625 : ℕ) : ℝ) * G.mean (fun _ ↦ 1) ≤
    G.mean (eval G (goalPoly 5)) := by
  have h := total_blocks_le G union
  have h0 := Block.total_nonneg G block0_valid
  have h1 := Block.total_nonneg G block1_valid
  have h2 := Block.total_nonneg G block2_valid
  have h3 := Block.total_nonneg G block3_valid
  have h4 := Block.total_nonneg G block4_valid
  have hs : (0 : ℝ) < scale := by
    have : 0 < scale := by decide +kernel
    exact_mod_cast this
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) hs)

/-- **The bound with two more terms**, for every graph. -/
theorem add_deviation_le :
    (8796093022208 * 5 ^ 4 * 2 : ℕ) * ∑ π, ∑ x, G.prob (π 0) x * G.deviation (m := 4) π x ^ 2 +
        slack * G.mean (eval G (slackPoly 5)) ≤
      scale * (G.mean (eval G (goalPoly 5)) - ((24 : ℕ) / (625 : ℕ) : ℝ) * G.mean fun _ ↦ 1) := by
  have h := total_blocks_add_le G
  have h0 := Block.total_nonneg G block0_valid
  have h1 := Block.total_nonneg G block1_valid
  have h2 := Block.total_nonneg G block2_valid
  have h3 := Block.total_nonneg G block3_valid
  have e : entry block4.form 0 0 = 8796093022208 := by decide +kernel
  have h4 := G.mul_deviation_le_total (m := 4) (k := 2) block4_valid (by norm_num) rfl rfl rfl
    (by rw [e]; norm_num)
  rw [e] at h4
  norm_num at h4 ⊢
  linarith

/-- If the bound is attained, all conflict masses are `1 / 5`. -/
theorem mass_eq (union : G.Union)
    (eq : G.mean (eval G (goalPoly 5)) = ((24 : ℕ) / (625 : ℕ) : ℝ) * G.mean fun _ ↦ 1)
    (v : V) (hv : 0 < G.weight v) (r : Fin 5) (hr : r ≠ G.row v) :
    ∑ t, G.prob r t * G.c v t = 1 / (5 : ℕ) := by
  have h := total_blocks_le G union
  rw [eq, sub_self, mul_zero] at h
  have h0 := Block.total_nonneg G block0_valid
  have h1 := Block.total_nonneg G block1_valid
  have h2 := Block.total_nonneg G block2_valid
  have h3 := Block.total_nonneg G block3_valid
  have zero := le_antisymm (by linarith) (Block.total_nonneg G block4_valid)
  exact G.sum_prob_mul_c_eq (m := 4) (k := 2) block4_valid zero (by norm_num) (by norm_num) rfl
    rfl rfl (by decide +kernel) hv hr

end FiveRows
