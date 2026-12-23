module

public import DenseLinks.Merge
public import DenseLinks.RestWeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Merging two rows, for weighted counts

A lower bound for the weighted count of the merged graph gives one for the original graph. Here the
merged graph need not have a random independent transversal as in `HasLaw`.
-/

public section

namespace DenseLinks.MeasuredGraph

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R]
variable {G : MeasuredGraph R V} {M Q : R} {f : V → V → ℝ}

/-- Weights on the merged graph for which its weighted count is at most `1`. -/
noncomputable def mergeLogWeight (M Q : R) (f : V → V → ℝ) (u : R → V → ℝ) (y : V → ℝ) (r : R)
    (a : V × V) : ℝ :=
  if r = M then 0 else if r = Q then u Q a.2 - Real.log (f a.1 a.2) - Real.log (y a.1)
    else u r a.2

theorem weight_merge_le_one (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (u : R → V → ℝ) {y : V → ℝ}
    (hy : ∀ m, 0 < y m) (hy' : ∀ m, G.restWeight M u m ≤ y m) :
    (G.merge M Q f hf hMQ).weight (mergeLogWeight M Q f u y) ≤ 1 := by
  classical
  set H : V → (R → V) → ℝ := fun m x ↦
    (if (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧ ∀ s, ¬ G.adj M m s (x s)
      then Real.exp (∑ r, if r = M then 0 else u r (x r)) else 0) / y m with hH
  have hH0 : ∀ m x, 0 ≤ H m x := fun m x ↦
    div_nonneg (by split_ifs <;> positivity) (hy m).le
  have hterm : ∀ z x : R → V,
      (G.merge M Q f hf hMQ).massProd (fun r ↦ (z r, x r)) *
        (if (G.merge M Q f hf hMQ).Indep (fun r ↦ (z r, x r))
          then Real.exp (∑ r, mergeLogWeight M Q f u y r (z r, x r)) else 0)
      ≤ (∏ r, G.mass M (z r)) * (G.massProd x * H (z Q) x) := by
    intro z x
    have hprod : (G.merge M Q f hf hMQ).massProd (fun r ↦ (z r, x r))
        = (∏ r, G.mass M (z r)) * G.massProd x * f (z Q) (x Q) := by
      simp only [massProd, merge, mergeMass, prod_mul_distrib]
      rw [prod_ite_eq' univ Q (fun r ↦ f (z r) (x r)), ite_eq_left (mem_univ Q)]
    have hzM : 0 ≤ ∏ r, G.mass M (z r) := prod_nonneg fun r _ ↦ G.mass_nonneg M (z r)
    have hrhs := mul_nonneg hzM (mul_nonneg (G.massProd_nonneg x) (hH0 (z Q) x))
    split_ifs with hind
    swap
    · simpa using hrhs
    rcases ((G.merge M Q f hf hMQ).massProd_nonneg fun r ↦ (z r, x r)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hrhs
    obtain ⟨hm, hq, hfne⟩ :=
      mass_pos_of_mergeMass_pos ((G.merge M Q f hf hMQ).mass_pos_of_massProd_pos h0 Q)
    have hfpos : 0 < f (z Q) (x Q) := (hf.nonneg _ _).lt_of_ne' (hfne rfl)
    have hgood : (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧
        ∀ s, ¬ G.adj M (z Q) s (x s) := by
      refine ⟨fun r s hr hs h ↦ hind r s ⟨G.ne h, hr, hs, .inl h⟩, fun s h ↦ ?_⟩
      by_cases hs : s = Q
      · subst hs
        exact (hf.safe _ _ (hfne rfl) hm hq).1 h
      · exact hind Q s ⟨Ne.symm hs, hMQ.symm, (G.ne h).symm, .inr (.inl ⟨rfl, h⟩)⟩
    have hexp : ∑ r, mergeLogWeight M Q f u y r (z r, x r)
        = (∑ r, if r = M then 0 else u r (x r)) - Real.log (f (z Q) (x Q))
          - Real.log (y (z Q)) := by
      have h : ∀ r, mergeLogWeight M Q f u y r (z r, x r)
          = (if r = M then 0 else u r (x r)) - (if r = Q then Real.log (f (z Q) (x Q)) else 0)
            - (if r = Q then Real.log (y (z Q)) else 0) := by
        intro r
        by_cases hr : r = M
        · subst hr; simp [mergeLogWeight, hMQ]
        by_cases hr' : r = Q
        · subst hr'; simp [mergeLogWeight, hr]
        · simp [mergeLogWeight, hr, hr']
      simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [hprod, hexp, Real.exp_sub, Real.exp_sub, Real.exp_log hfpos, Real.exp_log (hy _)]
    simp only [hH, ite_eq_left hgood]
    refine le_of_eq ?_
    have := (hy (z Q)).ne'
    field_simp
  have hequiv : ∀ F : (R → V × V) → ℝ,
      ∑ a, F a = ∑ x : R → V, ∑ z : R → V, F fun r ↦ (z r, x r) := by
    intro F
    rw [sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow R (fun _ ↦ V) (fun _ ↦ V)) _ _
      fun _ ↦ rfl
  calc (G.merge M Q f hf hMQ).weight (mergeLogWeight M Q f u y)
      ≤ ∑ x : R → V, ∑ z : R → V, (∏ r, G.mass M (z r)) * (G.massProd x * H (z Q) x) := by
        rw [weight, hequiv]
        exact sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ hterm z x
    _ = ∑ x : R → V, ∑ m, G.mass M m * (G.massProd x * H m x) :=
        sum_congr rfl fun x _ ↦
          sum_prod_mul_apply (p := fun _ ↦ G.mass M) (fun _ ↦ G.sum_mass M) Q
            fun m ↦ G.massProd x * H m x
    _ = ∑ m, G.mass M m * (G.restWeight M u m / y m) := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [restWeight, sum_div, mul_sum]
        exact sum_congr rfl fun x _ ↦ by simp only [hH]; ring
    _ ≤ ∑ m, G.mass M m := sum_le_sum fun m _ ↦
        mul_le_of_le_one_right (G.mass_nonneg M m) ((div_le_one (hy m)).mpr (hy' m))
    _ = 1 := G.sum_mass M

/-- The average of the logarithms of the new weights. -/
theorem sum_mergeLogWeight (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (u : R → V → ℝ)
    (y : V → ℝ) :
    ∑ r, ∑ a, G.mergeMass M Q f r a * mergeLogWeight M Q f u y r a
      = ∑ r, ∑ v, G.mass r v * u r v - ∑ m, G.mass M m * u M m
        - ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q)
        - ∑ m, G.mass M m * Real.log (y m) := by
  have hr : ∀ r, ∑ a, G.mergeMass M Q f r a * mergeLogWeight M Q f u y r a
      = ∑ v, G.mass r v * u r v - (if r = M then ∑ m, G.mass M m * u M m else 0)
        - (if r = Q then ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) else 0)
        - (if r = Q then ∑ m, G.mass M m * Real.log (y m) else 0) := by
    intro r
    by_cases hrM : r = M
    · subst hrM; simp [mergeLogWeight, hMQ]
    by_cases hrQ : r = Q
    · subst hrQ
      rw [ite_eq_right hrM, ite_eq_left rfl, ite_eq_left rfl, sub_zero, ← sum_mergeMass_snd hf r,
        ← sum_mergeMass_fst hf, ← Fintype.sum_prod_type', ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [mergeLogWeight, ite_eq_right hrM, ite_true, mergeMass]
      ring
    · simp only [ite_eq_right hrM, ite_eq_right hrQ, sub_zero, mergeLogWeight]
      exact sum_mergeMass_snd hf r (u r)
  simp only [hr, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **Merging two rows.** If the law with density `f` has mutual information at most `log 2`,
the bound for the merged graph gives the bound for the original graph. -/
theorem GoodUpTo.of_merge {k : ℕ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
    (hinfo : ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤ Real.log 2)
    (h : (G.merge M Q f hf hMQ).GoodUpTo k) : G.GoodUpTo (k + 1) := by
  intro u
  set A := ∑ m, G.mass M m * Real.exp (u M m) with hA
  have hA0 : 0 ≤ A := sum_nonneg fun m _ ↦ mul_nonneg (G.mass_nonneg M m) (Real.exp_pos _).le
  have hε : ∀ ε : ℝ, 0 < ε → Real.exp (∑ r, ∑ v, G.mass r v * u r v)
      ≤ 2 ^ (k + 1) * G.weight u + 2 ^ (k + 1) * A * ε := by
    intro ε hε
    set y : V → ℝ := fun m ↦ G.restWeight M u m + ε with hy
    have hypos : ∀ m, 0 < y m := fun m ↦ add_pos_of_nonneg_of_pos (restWeight_nonneg u m) hε
    have h1 := (h (mergeLogWeight M Q f u y)).trans (mul_le_mul_of_nonneg_left
      (weight_merge_le_one hf hMQ u hypos fun m ↦ (le_add_of_nonneg_right hε.le))
      (by positivity))
    change Real.exp (∑ r, ∑ a, G.mergeMass M Q f r a * _) ≤ _ at h1
    rw [sum_mergeLogWeight hf hMQ, mul_one] at h1
    set S := ∑ r, ∑ v, G.mass r v * u r v
    set I := ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q)
    have hsplit : ∑ m, G.mass M m * (u M m + Real.log (y m))
        = ∑ m, G.mass M m * u M m + ∑ m, G.mass M m * Real.log (y m) := by
      simp only [mul_add, sum_add_distrib]
    have hjensen : Real.exp (∑ m, G.mass M m * (u M m + Real.log (y m)))
        ≤ ∑ m, G.mass M m * (Real.exp (u M m) * y m) := by
      have := convexOn_exp.map_sum_le (t := univ) (w := G.mass M)
        (p := fun m ↦ u M m + Real.log (y m)) (fun m _ ↦ G.mass_nonneg M m) (G.sum_mass M)
        (fun _ _ ↦ Set.mem_univ _)
      simpa [Real.exp_add, Real.exp_log (hypos _)] using this
    have hsum : ∑ m, G.mass M m * (Real.exp (u M m) * y m) = G.weight u + A * ε := by
      rw [weight_eq_sum_restWeight (M := M), hA, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun m _ ↦ by simp only [hy]; ring
    calc Real.exp S
        = Real.exp (S - ∑ m, G.mass M m * u M m - I - ∑ m, G.mass M m * Real.log (y m))
          * Real.exp I * Real.exp (∑ m, G.mass M m * (u M m + Real.log (y m))) := by
          rw [hsplit, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ 2 ^ k * 2 * (G.weight u + A * ε) := by
          rw [← hsum]
          have h2 : Real.exp I ≤ 2 := by
            rw [← Real.exp_log two_pos]
            exact Real.exp_le_exp.mpr hinfo
          gcongr
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hB : 0 < 2 ^ (k + 1) * A + 1 := by positivity
  refine (hε (δ / (2 ^ (k + 1) * A + 1)) (by positivity)).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_iff₀ hB]
  nlinarith

end DenseLinks.MeasuredGraph
