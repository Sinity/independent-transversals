module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import OneTerm.Count

/-!
# Ten, eleven and twelve rows

There are `9 + e` rows and as many classes, with `e = 1, 2, 3`. Nine classes meet all rows. Each of
the other `e` classes meets four rows, which are different for different classes, with weight
`9 / 40`. So a row of this kind has weight `31 / 360` in each of the nine classes, and the other
rows have weight `1 / 9` there. We multiply all weights by `360`.

A choice without conflict is a bijection between rows and classes. If it has positive weight, there
are four possible rows for each of the `e` classes, and then `9!` choices for the nine classes. All
these choices have the same weight.
-/

public section

namespace OneTerm.Few

open Finset

/-- The weights, multiplied by `360`. -/
@[expose] def weight (e : ℕ) (i c : Fin (9 + e)) : ℚ :=
  if c.1 < 9 then if i.1 < 4 * e then 31 else 40 else if i.1 / 4 + 9 = c.1 then 81 else 0

/-- The weight of a row in each of the nine classes. -/
private def low (e : ℕ) (i : Fin (9 + e)) : ℚ := if i.1 < 4 * e then 31 else 40

private def factor (e : ℕ) (c : Fin (9 + e)) : ℚ := if c.1 < 9 then 1 else 81 / 31

theorem weight_nonneg (e : ℕ) (i c) : 0 ≤ weight e i c := by
  unfold weight
  split_ifs <;> norm_num

private theorem weight_le (e : ℕ) (i c) : weight e i c ≤ low e i * factor e c := by
  unfold weight low factor
  split_ifs <;> norm_num

/-- An upper bound for the sum over all bijections. -/
private theorem sum_perm_le (e : ℕ) : ∑ τ : Equiv.Perm (Fin (9 + e)), ∏ c, weight e (τ c) c ≤
    4 ^ e * Nat.factorial 9 * ((∏ i, low e i) * ∏ c, factor e c) := by
  let K := (∏ i, low e i) * ∏ c, factor e c
  have hK : ∀ τ : Equiv.Perm (Fin (9 + e)), ∏ c, weight e (τ c) c ≤ K := fun τ ↦ by
    refine (prod_le_prod₀ (fun c _ ↦ weight_nonneg e _ _) fun c _ ↦ weight_le e _ _).trans
      (le_of_eq ?_)
    rw [prod_mul_distrib, Equiv.prod_comp τ]
  have hK0 : 0 ≤ K := (prod_nonneg fun c _ ↦ weight_nonneg e _ _).trans (hK 1)
  let S : Finset (Fin (9 + e)) := {c | 9 ≤ c.1}
  have hS : Fintype.card (Fin (9 + e)) - #S = 9 := by
    have h1 : #({c : Fin (9 + e) | ¬ 9 ≤ c.1}) = 9 := by
      have h2 : ({c : Fin (9 + e) | ¬ 9 ≤ c.1} : Finset _) =
          (univ : Finset (Fin 9)).map (Fin.castAddEmb e) := by
        ext c
        simp only [mem_filter_univ, mem_map, mem_univ, true_and]
        exact ⟨fun h ↦ ⟨⟨c, by lia⟩, Fin.ext rfl⟩, by rintro ⟨d, rfl⟩; exact not_le.mpr d.2⟩
      rw [h2, card_map, card_univ, Fintype.card_fin]
    have h2 := card_filter_add_card_filter_not (s := univ) fun c : Fin (9 + e) ↦ 9 ≤ c.1
    rw [h1, card_univ] at h2
    lia
  -- The row of the class `9 + j` is `4 * j + s j`.
  let g : (Fin e → Fin 4) → Fin (9 + e) → Fin (9 + e) := fun s c ↦
    if h : 9 ≤ c.1 then Fin.ofNat (9 + e) (4 * (c.1 - 9) + s ⟨c.1 - 9, by lia⟩) else c
  have hle : ∀ τ : Equiv.Perm (Fin (9 + e)), ∏ c, weight e (τ c) c ≤
      ∑ s : Fin e → Fin 4, if ∀ c ∈ S, τ c = g s c then K else 0 := by
    intro τ
    by_cases h : ∀ c ∈ S, (τ c).1 / 4 + 9 = c.1
    · let s : Fin e → Fin 4 := fun j ↦ ⟨(τ (Fin.natAdd 9 j)).1 % 4, Nat.mod_lt _ (by norm_num)⟩
      refine (hK τ).trans ?_
      have hs : ∀ c ∈ S, τ c = g s c := by
        intro c hc
        have hc' : 9 ≤ c.1 := (mem_filter_univ c).mp hc
        have h1 : Fin.natAdd 9 ⟨c.1 - 9, by lia⟩ = c := Fin.ext (by simp; lia)
        have h2 := h c hc
        simp only [g, s, hc', dite_true, h1]
        refine Fin.ext ?_
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt] <;> lia
      refine le_trans (le_of_eq (ite_eq_left hs).symm)
        (single_le_sum (f := fun s ↦ if ∀ c ∈ S, τ c = g s c then K else 0) (fun s _ ↦ ?_)
          (mem_univ s))
      split_ifs
      exacts [hK0, le_rfl]
    · push Not at h
      obtain ⟨c, hc, h⟩ := h
      have hc' : 9 ≤ c.1 := (mem_filter_univ c).mp hc
      rw [prod_eq_zero (mem_univ c) (by
        rw [weight, ite_eq_right (not_lt.mpr hc'), ite_eq_right h])]
      refine sum_nonneg fun s _ ↦ ?_
      split_ifs
      exacts [hK0, le_rfl]
  refine (sum_le_sum fun τ _ ↦ hle τ).trans ?_
  rw [sum_comm]
  have hs : ∀ s ∈ (univ : Finset (Fin e → Fin 4)),
      ∑ τ : Equiv.Perm (Fin (9 + e)), (if ∀ c ∈ S, τ c = g s c then K else 0) ≤
        Nat.factorial 9 * K := by
    intro s _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := card_perm_le S (g s)
    rw [hS] at h
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hK0
    convert h
  refine (sum_le_card_nsmul _ _ _ hs).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

open scoped Classical in
/-- The same bound for the choices without conflict. -/
theorem sum_injective_le (e : ℕ) :
    ∑ x : Fin (9 + e) → Fin (9 + e) with Function.Injective x, ∏ i, weight e i (x i) ≤
      4 ^ e * Nat.factorial 9 * ((∏ i : Fin (9 + e), if i.1 < 4 * e then 31 else 40) *
        ∏ c : Fin (9 + e), if c.1 < 9 then 1 else 81 / 31) := by
  refine le_trans (le_of_eq ?_) (sum_perm_le e)
  symm
  refine sum_bij (fun τ _ ↦ ⇑τ⁻¹) (fun τ _ ↦ (mem_filter_univ _).mpr τ⁻¹.injective)
    (fun σ _ τ _ h ↦ inv_injective (DFunLike.coe_injective h)) (fun x hx ↦ ?_) fun τ _ ↦ ?_
  · refine ⟨(Equiv.ofBijective x (Finite.injective_iff_bijective.mp
      ((mem_filter_univ x).mp hx)))⁻¹, mem_univ _, ?_⟩
    rw [inv_inv]
    rfl
  · refine Eq.trans ?_ (Equiv.prod_comp τ fun i ↦ weight e i (τ⁻¹ i))
    exact prod_congr rfl fun c _ ↦ by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The inequality between numbers, for `n = 9 + e` rows. -/
@[expose] def Fails (e : ℕ) : Prop :=
  4 ^ e * Nat.factorial 9 * ((∏ i : Fin (9 + e), if i.1 < 4 * e then (31 : ℚ) else 40) *
      ∏ c : Fin (9 + e), if c.1 < 9 then (1 : ℚ) else 81 / 31) / 360 ^ (9 + e) <
    (9 + e).factorial / (9 + e : ℕ) ^ (9 + e) + ((9 + e : ℕ) ^ 3 *
      (∑ i ∈ range (9 + e), (1 / (i + 1) : ℚ) - 1) * (9 + e).factorial / (9 + e : ℕ) ^ (9 + e)) *
      ((∑ c, ((∑ i, (weight e i c / 360) ^ 2) * (∑ i, weight e i c / 360) -
        ∑ i, (weight e i c / 360) ^ 3) * (1 - ∑ i, weight e i c / 360)) /
          ((9 + e : ℕ) * ((9 + e : ℕ) - 1)))

theorem fails {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) : Fails e := by
  unfold Fails
  obtain rfl | rfl | rfl : e = 1 ∨ e = 2 ∨ e = 3 := by lia
  all_goals decide +kernel

theorem sum_weight {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) : ∀ i, ∑ c, weight e i c = 360 := by
  obtain rfl | rfl | rfl : e = 1 ∨ e = 2 ∨ e = 3 := by lia
  all_goals decide +kernel

end OneTerm.Few
