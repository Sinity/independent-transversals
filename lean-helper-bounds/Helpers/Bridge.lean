import Helpers.Start
import Helpers.Pair
import Integral.Rows
import Integral.Count
import MoreTransversals.Assembly

/-!
# From a closed family to the interface of the integral

`helped`: at a minimizer the rows satisfy `Integral.Rows.Helped`. `inputs`: `Integral.Inputs` for the
words of a closed family needs nothing but a lower bound for the mean omitted potential.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed bl deg mem_bl bl_eq_empty)
open Potential

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : (ι → κ) → ℝ} {X : ι → κ} {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ}
  {F : Finset (ι → κ)}

/-- The labels as rows with masses, blockers and potentials. -/
def rows (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (Q : (ι → κ) → ℝ) (X : ι → κ)
    (t : ℝ) : Integral.Rows ι (ι × κ) where
  row := Prod.fst
  μ _ := 1 / d
  B := bl G X
  r i := pot Q (d * t) (univ.erase i) X
  V u := pot Q (d * t) univ (update X u.1 u.2)

omit [DecidableEq κ] in
theorem sum_row (i : ι) (g : ι × κ → ℝ) : ∑ u with u.1 = i, g u = ∑ a, g (i, a) := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem rows_f (t : ℝ) (i : ι) : (rows G d Q X t).f i = fm G d X i := by
  change ∑ u with u.1 = i, (if bl G X u = ∅ then (1 / d : ℝ) else 0) = _
  rw [sum_row, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  rfl

theorem rows_x (t : ℝ) (i : ι) : (rows G d Q X t).x i = ex G d X i := by
  rw [Integral.Rows.x, rows_f, ex]

theorem rows_h (t : ℝ) (i : ι) : (rows G d Q X t).h i = hm G d X i := by
  change ∑ u with u.1 = i, (1 / d : ℝ) * (rows G d Q X t).X u = _
  rw [sum_row, hm, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  have e : (rows G d Q X t).X (i, a) = cr G d X (i, a) := by
    simp only [Integral.Rows.X, cr, rows_x]
    rfl
  rw [e]
  ring

/-- **The inputs of the rows at a minimizer.** -/
theorem helped (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 < t)
    (hmin : ∀ Y ∈ F, 1 ≤ pot Q (d * t) univ Y) : (rows G d Q X t).Helped t := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  refine
    { mass_nonneg := fun u ↦ by change (0 : ℝ) ≤ 1 / d; positivity
      mass_two := fun i ↦ ?_
      load := fun k ↦ ?_
      mean := fun i ↦ ?_
      nonneg := fun i ↦ pot_nonneg hQ hs
      floor := fun u ↦ ?_
      free := fun u hu ↦ hmin _ (h.move X hX u hu)
      single := fun u k hu ↦ ?_
      double := fun u j k hjk hu hS ↦ ?_ }
  · change ∑ u : ι × κ with u.1 = i, (1 / d : ℝ) = 2
    rw [sum_row i fun _ ↦ (1 / d : ℝ), sum_const, card_univ, h.size, nsmul_eq_mul]
    push_cast
    field_simp
  · change ∑ u : ι × κ with k ∈ bl G X u, (1 / d : ℝ) ≤ 1
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hd]
    refine Nat.cast_le.2 (le_trans (card_le_card fun u hu ↦ ?_) (h.degree (k, X k)))
    exact mem_filter.2 ⟨mem_univ _, (mem_bl.1 (mem_filter.1 hu).2).symm⟩
  · change ∑ u : ι × κ with u.1 = i, (1 / d : ℝ) * pot Q (d * t) univ (update X u.1 u.2) ≤ _
    rw [sum_row i fun u ↦ (1 / d : ℝ) * pot Q (d * t) univ (update X u.1 u.2), ← mul_sum, sum_pot_update_univ, h.size]
    change _ ≤ (2 + t) * pot Q (d * t) (univ.erase i) X
    push_cast
    refine le_of_eq ?_
    field_simp
  · change pot Q (d * t) (univ.erase u.1) X ≤ pot Q (d * t) univ (update X u.1 u.2)
    rw [← pot_update (notMem_erase u.1 univ) u.2]
    exact pot_erase_le hQ hs _
  · rw [rows_x, rows_f, rows_h]
    exact ⟨single_one h hX hQ ht hmin hu, single_two h hX hQ ht hmin hu⟩
  · rw [rows_x, rows_x] at hS ⊢
    exact double h hX hQ ht hmin hjk hu hS

theorem pot_smul (c s : ℝ) (S : Finset ι) : pot (fun τ ↦ c * Q τ) s S X = c * pot Q s S X := by
  simp only [pot, mul_sum, mul_assoc]

/-- A lower bound for the mean row gives the omitted potentials at a minimizer. -/
theorem rows_rule (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t v : ℝ} (ht : 0 < t)
    (hv : ∀ R : Integral.Rows ι (ι × κ), R.Helped t → Fintype.card ι * v ≤ ∑ i, R.r i)
    (h0 : 0 < pot Q (d * t) univ X)
    (hmin : ∀ Y ∈ F, pot Q (d * t) univ X ≤ pot Q (d * t) univ Y) :
    Fintype.card ι * v * pot Q (d * t) univ X ≤ ∑ i, pot Q (d * t) (univ.erase i) X := by
  set m := pot Q (d * t) univ X
  have h1 := hv _ (helped (Q := fun τ ↦ m⁻¹ * Q τ) h hX
    (fun τ ↦ mul_nonneg (inv_nonneg.2 h0.le) (hQ τ)) ht fun Y hY ↦ by
      rw [pot_smul, ← div_eq_inv_mul, one_le_div h0]
      exact hmin Y hY)
  change _ ≤ ∑ i, pot (fun τ ↦ m⁻¹ * Q τ) (d * t) (univ.erase i) X at h1
  simp only [pot_smul, ← mul_sum] at h1
  rwa [← div_eq_inv_mul, le_div_iff₀ h0] at h1

/-- The potentials of the integral. -/
theorem balance_pot (hd : (d : ℝ) ≠ 0) (S : Finset ι) (x : F) (t : ℝ) :
    Balance.pot (Balance.mass (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ)) univ)
      (Balance.matchRate (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ))) S x t =
      (1 / d) ^ Fintype.card ι * pot (ind F) (d * t) S x.1 := by
  have e (y : F) : Balance.mass (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ)) univ y *
      ∏ i ∈ S, (1 + t * Balance.matchRate (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ)) x y i) =
      (1 / d) ^ Fintype.card ι * agr (d * t) S x.1 y.1 := by
    rw [Balance.mass, prod_const, card_univ, agr]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Balance.matchRate]
    split_ifs
    · rw [one_div, inv_inv, mul_comm]
    · simp
  rw [Balance.pot, sum_congr rfl fun y _ ↦ e y, ← mul_sum,
    sum_coe_sort F fun y ↦ agr (d * t) S x.1 y, pot]
  congr 1
  simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

theorem startLoss_exp : Real.exp (Integral.value Integral.startLoss) = (1.01 : ℝ) ^ 18 := by
  rw [Integral.startLoss_eq, mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
  norm_num

/-- **The interface.** Only the lower bound `g` for the mean omitted potential at a minimizer is
left. The palette start is supplied. -/
theorem inputs (h : Closed G d F) (hF : F.Nonempty) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, ((1 / (4 * Integral.startZ - 10) : ℚ) : ℝ) ≤ t → ∀ X ∈ F,
      0 < pot (ind F) (d * t) univ X →
      (∀ Y ∈ F, pot (ind F) (d * t) univ X ≤ pot (ind F) (d * t) univ Y) →
      Fintype.card ι * g t * pot (ind F) (d * t) univ X ≤
        ∑ i, pot (ind F) (d * t) (univ.erase i) X) :
    Integral.Inputs (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ)) univ Integral.startZ
      Integral.startLoss g := by
  have hd := h.d_pos
  have ha : (0 : ℝ) < ((1 / (4 * Integral.startZ - 10) : ℚ) : ℝ) := by
    norm_num [Integral.startZ]
  have hp : (0 : ℝ) < (1 / d) ^ Fintype.card ι := by positivity
  refine ⟨fun _ _ _ ↦ by positivity, ?_, fun t ht ↦ ?_⟩
  · set a : ℝ := ((1 / (4 * Integral.startZ - 10) : ℚ) : ℝ)
    obtain ⟨Y, hY, h1⟩ := start (Q := ind F) h hF ind_nonneg (by positivity : 0 ≤ d * a)
    refine ⟨⟨Y, hY⟩, ?_⟩
    have e1 : d * a * (meanZ / d) = Integral.startZ * a := by
      rw [meanZ, Integral.startZ]
      push_cast
      field_simp
    have e2 (y : F) : Balance.mass (fun y : F ↦ y.1) (fun _ _ ↦ 1 / (d : ℝ)) univ y =
        (1 / d) ^ Fintype.card ι := by rw [Balance.mass, prod_const, card_univ]
    rw [e1, sum_ind] at h1
    rw [balance_pot hd.ne', startLoss_exp, card_univ, sum_congr rfl fun y _ ↦ e2 y, sum_const,
      card_univ, Fintype.card_coe, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left h1 hp.le
    linarith
  · have t0 : 0 < t := ha.trans_le ht
    obtain ⟨X, hX, hmin⟩ := exists_min_image F (pot (ind F) (d * t) univ) hF
    have h0 : 0 < pot (ind F) (d * t) univ X :=
      (pow_pos (mul_pos hd t0) _).trans_le (pow_le_pot (by positivity) hX)
    refine ⟨⟨X, hX⟩, fun y ↦ ?_, ?_⟩
    · rw [balance_pot hd.ne', balance_pot hd.ne']
      exact mul_le_mul_of_nonneg_left (hmin y.1 y.2) hp.le
    · simp only [balance_pot hd.ne', ← mul_sum, card_univ]
      have h1 := mul_le_mul_of_nonneg_left (hg t ht X hX h0 hmin) hp.le
      refine (le_of_eq (by ring)).trans (h1.trans (le_of_eq ?_))
      congr!

end

end Helpers
