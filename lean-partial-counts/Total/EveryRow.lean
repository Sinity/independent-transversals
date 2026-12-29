import Total.Row
import Worst.Support
import Worst.Endpoint

/-!
# Every row at low activities

Theorem 1.6 of *The ring minimizes weighted sums*. The empty weight is
`1/t`, and the paper's parameter is `r = frac t`. The finite comparison
fails at every higher activity, even with strictly positive masses.
-/

open Neutral Finset
open scoped Classical
namespace Worst
noncomputable section

def finiteValue (n : ℕ) (t : ℝ) :=
  1 - 1/√(1+4*t) * ((1-frac t^(2*n))/(1+frac t^(2*n)))

lemma finite_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    finiteValue n t = ringOcc n t := by
  obtain ⟨hp, -, -, -⟩ := par_spec ht
  rw [finiteValue, ringOcc, ringZ, root_eq ht, add_sub_cancel_left, frac, div_pow]
  have hq : 0 < (1+par t)^(2*n) := by positivity
  have hp' : 0 < par t^(2*n) := by positivity
  field_simp

lemma finite_strict {t : ℝ} (ht : 0 < t) (n : ℕ) :
    1-1/√(1+4*t) < finiteValue n t := by
  have hr := (frac_spec ht).1.1
  have h : 0 < frac t^(2*n) := by positivity
  rw [finiteValue, sub_lt_sub_iff_left]
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

section
variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The bound includes one and two rows. The iff requires at least three. -/
theorem every_row (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hl : Below t) (i : R) :
    let n := Fintype.card R
    finiteValue n t ≤ useAt G m (1/t) i ∧
    (3 ≤ n → (useAt G m (1/t) i = finiteValue n t ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G m p)) := by
  dsimp only
  rw [useAt_eq G m ht, finite_eq ht]
  exact ⟨ringOcc_le hG ht hl i, fun hn ↦
    eq_comm.trans (Total.Row.row_ring_eq_iff hG hn ht hl i)⟩

theorem ring_attains (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (hl : Below t)
    (hn : 2 ≤ Fintype.card R)
    (h : ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G m p) (i : R) :
    useAt G m (1/t) i = finiteValue (Fintype.card R) t := by
  have : NeZero (Fintype.card R) := ⟨by omega⟩
  let e := Fintype.equivFin R
  rw [useAt_eq G m ht, finite_eq ht]
  exact Total.Row.occupancy_of_ringLike hG e ((Total.ringLike_iff hG hn e).mpr h) ht hl i

theorem single_row (hG : IsSystem G m) {t : ℝ} (ht : 0 < t)
    (hn : Fintype.card R = 1) (i : R) : useAt G m (1/t) i = finiteValue 1 t := by
  have he : (univ : Finset R).erase i = ∅ := by
    rw [← card_eq_zero, card_erase_of_mem (mem_univ i), card_univ, hn]
  have hr := (frac_spec ht).1.1
  have hlt : 0 < 1-frac t := sub_pos.mpr (frac_spec ht).1.2
  have ha : 1/frac t - frac t + 2*del (frac t) 0 = 1/t + 2 := by
    rw [del]
    conv_rhs => rw [(frac_spec ht).2.1]
    field_simp
    ring
  rw [useAt_eq G m ht, occupancy_eq hG.nonneg ht, count_row (mem_univ i),
    he, finite_eq ht, ringOcc, ← Total.Row.ring_empty ht 0 (r := frac t) rfl, ha]
  simp [FreeLabel.count_empty, hG.rows, div_eq_mul_inv]

end

/-- A positive-mass counterexample at each activity above the crossing. -/
theorem above_fails {t : ℝ} (ht : 0 < t) (hl : ¬ Below t) :
    ∃ (R : Type) (L : R → Type) (_ : Fintype R) (_ : ∀ i, Fintype (L i))
      (G : SimpleGraph (Σ i, L i)) (m : (Σ i, L i) → ℝ) (i : R),
      IsSystem G m ∧ (∀ v, 0 < m v) ∧ useAt G m (1/t) i < finiteValue (Fintype.card R) t := by
  obtain ⟨R, _, G, m, i, hG, hp⟩ := exists_violation ht hl
  have hm : occupancy G m t i ∈ positiveValues t := by
    rw [positiveValues_eq ht]
    exact ⟨R, fun _ ↦ Fin 3, _, _, G, m, i, hG, rfl⟩
  obtain ⟨S, L, _, _, H, w, j, hH, hw, he⟩ := hm
  exact ⟨S, L, _, _, H, w, j, hH, hw, he.trans_lt (hp.trans (finite_strict ht _))⟩

theorem every_row_iff {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (he : Crossing τ) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ i, Fintype (L i)]
      (G : SimpleGraph (Σ i, L i)) (m : (Σ i, L i) → ℝ), IsSystem G m →
      (∀ v, 0 < m v) → ∀ i : R, finiteValue (Fintype.card R) t ≤ useAt G m (1/t) i) ↔ t ≤ τ := by
  obtain ⟨u, -, -, -, hu, h⟩ := crossing_exists
  rw [(hu τ hτ).mp he, ← h t ht]
  refine ⟨fun hAll ↦ ?_, fun hl _ _ _ _ _ _ hG _ i ↦ (every_row hG ht hl i).1⟩
  by_contra hl
  obtain ⟨R, L, _, _, G, m, i, hG, hm, hp⟩ := above_fails ht hl
  exact hp.not_ge (hAll R L G m hG hm i)

end
end Worst
