module

public import ClearSets.AllSizes.Loss
public import ClearSets.AllSizes.Step
public import ClearSets.ManyClear.Main
import Mathlib.Tactic.Linarith

/-!
# Rows with their own labels

The results of `Step` and `Loss` for rows with label types of their own.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)] {μ : ∀ i, V i → ℝ}
  {G : SimpleGraph (Σ i, V i)}

lemma law_common (h0 : ∀ i v, 0 ≤ μ i v) (h1 : ∀ i, ∑ v, μ i v = 1) : Law (common μ) := by
  refine ⟨fun i p ↦ ?_, fun i ↦ ?_⟩
  · rw [common]
    split_ifs
    exacts [h0 _ _, le_rfl]
  · simp only [common, sum_common i fun p ↦ μ p.1 p.2, h1]

/-- The step, with the mean number of clear rows written as the first moment. -/
theorem moment_succ_common (h0 : ∀ i v, 0 ≤ μ i v) (h1 : ∀ i, ∑ v, μ i v = 1) (m : ℕ) :
    (moment (common μ) (commonGraph μ G) univ 1 - m) * moment (common μ) (commonGraph μ G) univ m ≤
      (m + 1) * moment (common μ) (commonGraph μ G) univ (m + 1) := by
  have h2 := moment_succ_ge (G := commonGraph μ G) (law_common h0 h1) univ m
  have e : num (commonGraph μ G) univ 1 = fun x ↦ (#(clear (commonGraph μ G) univ x) : ℝ) :=
    funext fun x ↦ by rw [num, Nat.choose_one_right]
  rwa [← e] at h2

/-- Sets of at most `n / 2` clear rows. -/
theorem loss_le_moment {J W : Type*} [Fintype J] [Fintype W] {ν : J → W → ℝ}
    {H : SimpleGraph (J × W)} (h : System ν H) {m : ℕ} (hm : 2 * m ≤ Fintype.card J) :
    ((Fintype.card J).choose m : ℝ) / 2 ^ m * (4 : ℝ) ^ (-((m : ℝ) ^ 2 / Fintype.card J)) ≤
      moment ν H univ m :=
  (Loss.choose_mul_rpow_le hm).trans (prod_le_moment h (by omega))

end ClearSets
