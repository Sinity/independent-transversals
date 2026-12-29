import Weight.Final
import Weight.Empty

/-! # The activity bound in the original normalizations

Use the scaling identities of Weight.Empty and the graph conversion
of Weight.Main. The empty weight in the mass-two system is 1/t.
-/

open Neutral Finset
open scoped Classical
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

theorem hard_final_le [Nonempty R] (hG : IsSystem G μ)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 456632/100000) :
    let n := Fintype.card R
    ell t ^ n + (1 / ell t) ^ n ≤ count G μ (fun _ => 1/t) univ := by
  have hb := total_final_le hG ht.le hu
  rw [count_scale ht, ring_scale _ ht] at hb
  exact (mul_le_mul_iff_right₀ (pow_pos ht (Fintype.card R))).mp hb

theorem hard_final_eq_iff (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 456632/100000) :
    let n := Fintype.card R
    count G μ (fun _ => 1/t) univ = ell t ^ n + (1 / ell t) ^ n ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G μ p := by
  have he := total_final_eq_iff hG hn ht hu
  rw [count_scale ht, ring_scale _ ht, mul_right_inj' (pow_pos ht (Fintype.card R)).ne'] at he
  exact he

theorem graph_final_le [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 456632/100000) :
    ringZ (Fintype.card R) t ≤ ∑ x with IsChoice G univ x, (t/d) ^ #{i | x i ≠ none} := by
  refine (total_final_le (CheckFree.isSystem_of_graph hd G rows degree) ht hu).trans_eq
    (sum_congr rfl fun x _ => ?_)
  rw [weight, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [div_eq_mul_inv]

end Weight
