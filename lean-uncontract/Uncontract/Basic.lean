module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
public import Statement

/-! # Weighted sums over transversals, geometric means, and the infimum `C` -/

@[expose] public section

open Finset
open scoped Classical

namespace Uncontract

variable {ι V : Type} [Fintype ι] [Fintype V]

/-- The weight of all transversals, without the factor `d⁻ⁿ`. -/
noncomputable def total (row : V → ι) (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  ∑ T ∈ transversals row G, ∏ i, w (T i)

theorem Z_eq (row : V → ι) (d : ℕ) (G : SimpleGraph V) (w : V → ℝ) :
    Z row d G w = total row G w / (d : ℝ) ^ Fintype.card ι := rfl

theorem mem_transversals {row : V → ι} {G : SimpleGraph V} {T : ι → V} :
    T ∈ transversals row G ↔ (∀ i, row (T i) = i) ∧ ∀ i j, ¬ G.Adj (T i) (T j) := by
  simp [transversals]

theorem total_nonneg (row : V → ι) (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ total row G w := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

theorem total_one (row : V → ι) (G : SimpleGraph V) :
    total row G (fun _ => 1) = #(transversals row G) := by simp [total]

theorem prod_rows (row : V → ι) (w : V → ℝ) :
    ∏ i, ∏ x with row x = i, w x = ∏ x, w x :=
  prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem geomMeans_eq (row : V → ι) (d : ℕ) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    geomMeans row d w = (∏ x, w x) ^ (1 / (2 * d) : ℝ) := by
  rw [geomMeans, Real.finsetProd_rpow _ _ (fun i _ => prod_nonneg fun x _ => hw x), prod_rows]

theorem geomMeans_pos (row : V → ι) (d : ℕ) {w : V → ℝ} (hw : ∀ x, 0 < w x) :
    0 < geomMeans row d w :=
  prod_pos fun _ _ => Real.rpow_pos_of_pos (prod_pos fun x _ => hw x) _

theorem geomMeans_one (row : V → ι) (d : ℕ) : geomMeans row d (fun _ => 1) = 1 := by
  simp [geomMeans]

theorem Z_nonneg (row : V → ι) (d : ℕ) (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ Z row d G w := div_nonneg (total_nonneg row G hw) (by positivity)

theorem C_le (row : V → ι) (d : ℕ) (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 < w x) :
    C row d G ≤ Z row d G w / geomMeans row d w := by
  refine ciInf_le (f := fun w : {w : V → ℝ // ∀ x, 0 < w x} => Z row d G w / geomMeans row d w)
    ⟨0, ?_⟩ ⟨w, hw⟩
  rintro _ ⟨v, rfl⟩
  exact div_nonneg (Z_nonneg row d G fun x => (v.2 x).le) (geomMeans_pos row d v.2).le

theorem le_C (row : V → ι) (d : ℕ) (G : SimpleGraph V) {c : ℝ}
    (h : ∀ w : V → ℝ, (∀ x, 0 < w x) → c ≤ Z row d G w / geomMeans row d w) :
    c ≤ C row d G := by
  have : Nonempty {w : V → ℝ // ∀ x, 0 < w x} := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩
  exact le_ciInf fun w => h w w.2

/-- The inequality of the arithmetic and the geometric mean, as a statement on products. -/
theorem pow_card_mul_prod_le {α : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    (#s : ℝ) ^ #s * ∏ x ∈ s, w x ≤ (∑ x ∈ s, w x) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 / #s : ℝ)) w
    (fun _ _ => by positivity) (by simp [hc.ne']) hw
  rw [Real.finsetProd_rpow _ _ hw, ← mul_sum] at h
  have hp : 0 ≤ ∏ x ∈ s, w x := prod_nonneg hw
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h #s
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one,
    mul_pow] at h'
  calc (#s : ℝ) ^ #s * ∏ x ∈ s, w x
      ≤ (#s : ℝ) ^ #s * ((#s : ℝ)⁻¹ ^ #s * (∑ x ∈ s, w x) ^ #s) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]

end Uncontract
