module

public import ClearSets.ManyClear.Clear
public import ClearSets.ManyClear.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Conflicts between two rows

`meet μ G i j` is the probability of a conflict between the rows `i` and `j`. If every label has
conflicts in one other row only, then the mean number of sets of `m` clear rows is a coefficient of
the matching polynomial for these probabilities (`moment_eq_coeff`).
-/

@[expose] public section

namespace ClearSets

open Finset ClearRows.Links Polynomial
open scoped Classical

variable {I V : Type*} [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}

/-- The probability of a conflict between two rows. -/
noncomputable def meet (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (i j : I) : ℝ :=
  ∑ u, μ i u * load μ G (i, u) j

/-- The laws of the rows on the pairs of a row and a label. -/
noncomputable def lift (μ : I → V → ℝ) (i : I) (p : I × V) : ℝ := if p.1 = i then μ i p.2 else 0

lemma load_nonneg (h : Law μ) (p : I × V) (k : I) : 0 ≤ load μ G p k :=
  sum_nonneg fun v _ ↦ by split_ifs; exacts [h.nonneg k v, le_rfl]

lemma meet_nonneg (h : Law μ) (i j : I) : 0 ≤ meet μ G i j :=
  sum_nonneg fun u _ ↦ mul_nonneg (h.nonneg i u) (load_nonneg h _ _)

variable [Fintype I]

lemma sum_lift (i : I) (f : I × V → ℝ) : ∑ p, lift μ i p * f p = ∑ v, μ i v * f (i, v) := by
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i) fun k _ hk ↦
    sum_eq_zero fun v _ ↦ by rw [lift, ite_eq_right hk, zero_mul]]
  exact sum_congr rfl fun v _ ↦ by rw [lift, ite_eq_left rfl]

lemma mass_lift (p : I × V) (j : I) : mass G (lift μ) j p = load μ G p j := by
  rw [mass, sum_lift, load]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [conf, mul_ite, mul_one, mul_zero]

lemma link_lift : link G (lift μ) = meet μ G := funext₂ fun i j ↦ by
  rw [link, sum_lift, meet]
  exact sum_congr rfl fun p _ ↦ by rw [mass_lift]

lemma meet_symm (i j : I) : meet μ G i j = meet μ G j i := by rw [← link_lift, link_symm]

lemma sum_lift_eq_one (h : Law μ) (i : I) : ∑ p, lift μ i p = 1 := by
  have := sum_lift (μ := μ) i fun _ ↦ 1
  simpa only [mul_one, h.sum_one] using this

/-- **The matching polynomial.** -/
theorem moment_eq_coeff (h : Law μ) (one : OneRow G (lift μ)) (m : ℕ) :
    moment μ G univ m = (mu (meet μ G) univ).coeff m := by
  rw [← link_lift, ← mean_eq_mu (sum_lift_eq_one h) one, ClearRows.Links.mean, finsetSum_coeff]
  simp only [coeff_C_mul, w_eq, coeff_one_add_X_pow]
  refine Fintype.sum_of_injective (fun (x : I → V) i ↦ (i, x i))
    (fun x y hxy ↦ funext fun i ↦ (Prod.ext_iff.mp (congrFun hxy i)).2) _ _ (fun x hx ↦ ?_)
      fun x ↦ ?_
  · obtain ⟨i, hi⟩ : ∃ i, (x i).1 ≠ i := by
      by_contra h2
      push Not at h2
      exact hx ⟨fun i ↦ (x i).2, funext fun i ↦ Prod.ext (h2 i).symm rfl⟩
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · have e2 : ClearRows.Links.free G univ (fun i ↦ (i, x i)) = #(clear G univ x) :=
      congrArg card (filter_congr fun i _ ↦ Iff.rfl)
    rw [e2, num]
    exact congrArg (· * _) (prod_congr rfl fun i _ ↦ (ite_eq_left rfl).symm)

end ClearSets
