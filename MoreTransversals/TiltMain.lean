module

public import MoreTransversals.TiltBound
public import ConstantNine.Main

@[expose] public section

/-! # The statements in the terms of Mathlib -/

namespace Potential

open Finset Function
open ConstantTen (Closed cross graph_mem exists_graph bl_eq_empty)

open scoped Classical in
theorem closed_cross {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d)))
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F) :
    Closed (cross G) d F :=
  { pos := hd
    size := Fintype.card_fin _
    rows := fun u v e ↦ e.2
    degree := fun v ↦ (card_le_card fun w hw ↦ by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact hw.1).trans (hdeg v)
    indep := fun f hf i j e ↦ hind f hf i j e.2 e.1
    move := fun f hf v hv ↦ hmove f hf v.1 v.2 fun j hj e ↦
      bl_eq_empty.1 hv j ⟨e, hj.symm⟩ }

theorem pot_univ_eq {n m : ℕ} (Q : (Fin n → Fin m) → ℝ) (s : ℝ) (X : Fin n → Fin m) :
    pot Q s univ X = ∑ τ, Q τ * (1 + s) ^ #{i | X i = τ i} := by
  simp only [pot, agr, prod_ite, prod_const, one_pow, mul_one]

theorem pot_erase_eq {n m : ℕ} (Q : (Fin n → Fin m) → ℝ) (s : ℝ) (X : Fin n → Fin m) (i : Fin n) :
    pot Q s (univ.erase i) X = ∑ τ, Q τ * (1 + s) ^ #{j | j ≠ i ∧ X j = τ j} := by
  simp only [pot, agr, prod_ite, prod_const, one_pow, mul_one]
  refine sum_congr rfl fun τ _ ↦ ?_
  congr 3
  ext j
  simp

open scoped Classical in
/-- Haxell's theorem in the form needed here. -/
theorem nonempty_all {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ({f | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} : Finset (Fin n → Fin (2 * d))).Nonempty := by
  have h := ConstantNine.uniform_count' hd G hdeg
  rw [← card_pos]
  have h0 : (0 : ℝ) < ((d : ℝ) / 9) ^ n := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  exact_mod_cast h0.trans_le h

end Potential
