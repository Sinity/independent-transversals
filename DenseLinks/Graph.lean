module

public import DenseLinks.Basic
public import DenseLinks.Measured
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphs with rows of equal size

A graph with rows of `2d` labels and maximum degree at most `d` is a measured graph with masses
`1/(2d)`. If its weighted count is at least `2⁻ᵏ` times the product of the geometric means, with
`k + 1` the number of rows, then it has at least `2dⁿ` independent transversals.
-/

@[expose] public section

namespace DenseLinks

open Finset

variable {R : Type*} [Fintype R] {L : R → Type*}

theorem sum_ite_eq_ncard {α : Type*} [Fintype α] (p : α → Prop)
    {_ : DecidablePred p} : ∑ a, (if p a then (1 : ℝ) else 0) = {a | p a}.ncard := by
  rw [sum_boole, ← Set.ncard_coe_finset, coe_filter_univ]

open scoped Classical in
/-- An ordinary graph with rows of `2d` labels, as a measured graph with masses `1/(2d)`. -/
noncomputable def toMeasured {d : ℕ} (hd : 0 < d) (e : ∀ r, Fin (2 * d) ≃ L r)
    (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d) :
    MeasuredGraph R (Fin (2 * d)) where
  mass _ _ := 1 / (2 * d)
  adj r v s w := r ≠ s ∧ G.Adj ⟨r, e r v⟩ ⟨s, e s w⟩
  mass_nonneg _ _ := by positivity
  sum_mass _ := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  symm h := ⟨h.1.symm, h.2.symm⟩
  ne h := h.1
  sum_nbr_le r v _ := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    let ψ : (Σ _ : R, Fin (2 * d)) ≃ Σ r, L r := Equiv.sigmaCongrRight e
    have hcard : {p : Σ _ : R, Fin (2 * d) | r ≠ p.1 ∧ G.Adj ⟨r, e r v⟩ ⟨p.1, e p.1 p.2⟩}.ncard
        = crossDegree G ⟨r, e r v⟩ := by
      rw [crossDegree, ← Set.ncard_image_of_injective _ ψ.injective]
      congr 1
      ext u
      obtain ⟨p, rfl⟩ := ψ.surjective u
      rw [ψ.injective.mem_set_image]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩
    change ∑ s, ∑ w, 1 / (2 * (d : ℝ)) * @ite ℝ (r ≠ s ∧ G.Adj ⟨r, e r v⟩ ⟨s, e s w⟩)
      (Classical.propDecidable _) 1 0 ≤ 1 / 2
    calc _ = (1 / (2 * d) : ℝ) * crossDegree G ⟨r, e r v⟩ := by
          simp only [← mul_sum]
          rw [← Fintype.sum_sigma']
          exact congrArg (1 / (2 * (d : ℝ)) * ·) ((sum_ite_eq_ncard fun p : Σ _ : R, Fin (2 * d) ↦
            r ≠ p.1 ∧ G.Adj ⟨r, e r v⟩ ⟨p.1, e p.1 p.2⟩).trans (congrArg Nat.cast hcard))
      _ ≤ 1 / (2 * d) * d := by gcongr; exact hdeg _
      _ = 1 / 2 := by field_simp

theorem nbrMass_toMeasured {d : ℕ} (hd : 0 < d) (e : ∀ r, Fin (2 * d) ≃ L r)
    (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d) {r s : R} (hrs : r ≠ s)
    (v : Fin (2 * d)) :
    (toMeasured hd e G hdeg).nbrMass r v s = linkDegree G ⟨r, e r v⟩ s / (2 * d) := by
  have hcard : {w : Fin (2 * d) | r ≠ s ∧ G.Adj ⟨r, e r v⟩ ⟨s, e s w⟩}.ncard
      = linkDegree G ⟨r, e r v⟩ s := by
    rw [linkDegree, ← Set.ncard_image_of_injective _ (e s).injective]
    congr 1
    ext u
    obtain ⟨w, rfl⟩ := (e s).surjective u
    rw [(e s).injective.mem_set_image]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hrs, h⟩⟩
  change ∑ w, 1 / (2 * (d : ℝ)) * @ite ℝ (r ≠ s ∧ G.Adj ⟨r, e r v⟩ ⟨s, e s w⟩)
    (Classical.propDecidable _) 1 0 = _
  rw [← mul_sum, sum_ite_eq_ncard, hcard]
  ring

/-- From weighted counts to counts. -/
theorem two_mul_pow_le_count_of_goodUpTo [Nonempty R] [DecidableEq R] {d : ℕ} (hd : 0 < d)
    (e : ∀ r, Fin (2 * d) ≃ L r) (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d)
    (hgood : (toMeasured hd e G hdeg).GoodUpTo (Fintype.card R - 1)) :
    2 * d ^ Fintype.card R ≤ count G := by
  let G' := toMeasured hd e G hdeg
  have hcount : {x | G'.Indep x}.ncard = count G := by
    rw [count, ← Set.ncard_image_of_injective _ (Equiv.piCongrRight e).injective]
    congr 1
    ext y
    obtain ⟨x, rfl⟩ := (Equiv.piCongrRight e).surjective y
    rw [(Equiv.piCongrRight e).injective.mem_set_image]
    exact ⟨fun h r s hrs hadj ↦ h r s ⟨hrs, hadj⟩, fun h r s hadj ↦ h r s hadj.1 hadj.2⟩
  have hprod : ∀ x, G'.massProd x = (1 / (2 * d)) ^ Fintype.card R := fun x ↦ by
    simp [MeasuredGraph.massProd, G', toMeasured]
  have hweight : G'.weight (fun _ _ ↦ 0) = count G / (2 * d) ^ Fintype.card R := by
    simp only [MeasuredGraph.weight, hprod, sum_const_zero, Real.exp_zero, ← mul_sum]
    rw [sum_ite_eq_ncard, hcount, one_div, inv_pow]
    ring
  have h := hgood fun _ _ ↦ 0
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hweight, hn] at h
  simp only [mul_zero, sum_const_zero, Real.exp_zero, Nat.add_sub_cancel] at h
  rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul, mul_pow, pow_succ (2 : ℝ) n,
    mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (by positivity)
  rw [hn]
  exact_mod_cast h'

end DenseLinks
