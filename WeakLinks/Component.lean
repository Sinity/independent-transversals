module

public import WeakLinks.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import DenseLinks.Forest
import DenseLinks.TwoRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# The law of a component

Let `H` be a graph of links inside the blocks. If the rows of a block, with the links of `H`, can be
merged along dense links and then along a forest, then there is a random choice of one label from
each row of the block that avoids all conflicts on links of `H`, chooses every label with the same
probability, and has large entropy. The edges inside the block make the entropy smaller, but the
labels then have fewer neighbours outside, and the two effects cancel.
-/

public section

namespace WeakLinks

open Finset Real DenseLinks
open scoped Classical

variable {R B : Type} {d : ℕ}

private theorem sum_ite_eq_ncard {α : Type*} [Fintype α] (p : α → Prop)
    {_ : DecidablePred p} : ∑ a, (if p a then (1 : ℝ) else 0) = {a | p a}.ncard := by
  rw [sum_boole, ← Set.ncard_coe_finset, coe_filter_univ]

private theorem sum_sum_ite_eq_ncard {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop)
    {_ : ∀ a b, Decidable (p a b)} :
    ∑ a, ∑ b, (if p a b then (1 : ℝ) else 0) = {q : α × β | p q.1 q.2}.ncard := by
  rw [← sum_ite_eq_ncard, Fintype.sum_prod_type]

/-- The neighbours along links of `H` lie inside the block. -/
private theorem inside_add_outside [Finite R] {G : SimpleGraph (R × Fin (2 * d))}
    (hdeg : ∀ v, degree G v ≤ d) {b : R → B} {H : SimpleGraph R}
    (hH : ∀ r s, H.Adj r s → b r = b s) {β : B} (r : {r // b r = β}) (v : Fin (2 * d)) :
    {p : {r // b r = β} × Fin (2 * d) | H.Adj r p.1 ∧ G.Adj (r, v) (p.1, p.2)}.ncard +
      outside G b (r, v) ≤ d := by
  have hinj : Function.Injective fun p : {r // b r = β} × Fin (2 * d) ↦ ((p.1 : R), p.2) :=
    fun p q h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rw [← Set.ncard_image_of_injective _ hinj, outside, ← Set.ncard_union_eq]
  · refine (Set.ncard_le_ncard ?_).trans (hdeg (r, v))
    rintro u (⟨p, hp, rfl⟩ | hu)
    · exact ⟨hp.1.ne', hp.2⟩
    · exact ⟨fun h ↦ hu.1 (congrArg b h), hu.2⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hu
    exact hu.1 (hH _ _ hp.1).symm

/-- A block with the links of `H`, as a measured graph with masses `1 / (2 d)`. -/
private noncomputable def block [Fintype R] (hd : 0 < d) (G : SimpleGraph (R × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) (b : R → B) (H : SimpleGraph R)
    (hH : ∀ r s, H.Adj r s → b r = b s) (β : B) :
    MeasuredGraph {r // b r = β} (Fin (2 * d)) where
  mass _ _ := 1 / (2 * d)
  adj r v s w := H.Adj r s ∧ G.Adj (r, v) (s, w)
  mass_nonneg _ _ := by positivity
  sum_mass _ := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  symm h := ⟨h.1.symm, h.2.symm⟩
  ne h := fun e ↦ h.1.ne (congrArg Subtype.val e)
  sum_nbr_le r v _ := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h : {p : {r // b r = β} × Fin (2 * d) | H.Adj r p.1 ∧ G.Adj (r, v) (p.1, p.2)}.ncard ≤ d :=
      (Nat.le_add_right _ _).trans (inside_add_outside hdeg hH r v)
    simp only [← mul_sum]
    refine (congrArg (1 / (2 * (d : ℝ)) * ·) (sum_sum_ite_eq_ncard
      fun (s : {r // b r = β}) w ↦ H.Adj r s ∧ G.Adj (r, v) (s, w))).trans_le ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (({p : {r // b r = β} × Fin (2 * d) |
      H.Adj r p.1 ∧ G.Adj (r, v) (p.1, p.2)}.ncard : ℕ) : ℝ) ≤ d := by exact_mod_cast h
    linarith

section
variable [Fintype R] (hd : 0 < d) {G : SimpleGraph (R × Fin (2 * d))}
  (hdeg : ∀ v, degree G v ≤ d) {b : R → B} {H : SimpleGraph R}
  (hH : ∀ r s, H.Adj r s → b r = b s) {β : B}

private theorem degree_block_le (r : {r // b r = β}) (v : Fin (2 * d)) :
    (block hd G hdeg b H hH β).degree r v ≤ 1 / 2 * (1 - (outside G b (r, v) / d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (({p : {r // b r = β} × Fin (2 * d) |
      H.Adj r p.1 ∧ G.Adj (r, v) (p.1, p.2)}.ncard : ℕ) : ℝ) + outside G b (r, v) ≤ d := by
    exact_mod_cast inside_add_outside hdeg hH r v
  change ∑ s : {r // b r = β}, ∑ w, 1 / (2 * (d : ℝ)) *
    @ite ℝ (H.Adj r s ∧ G.Adj (r, v) (s, w)) (Classical.propDecidable _) 1 0 ≤ _
  simp only [← mul_sum]
  refine (congrArg (1 / (2 * (d : ℝ)) * ·) (sum_sum_ite_eq_ncard
    fun (s : {r // b r = β}) w ↦ H.Adj r s ∧ G.Adj (r, v) (s, w))).trans_le ?_
  field_simp
  linarith

private theorem nbrMass_block {r s : {r // b r = β}} (h : H.Adj r s) (v : Fin (2 * d)) :
    (block hd G hdeg b H hH β).nbrMass r v s = linkDegree G (r, v) s / (2 * d) := by
  have hset : {w | H.Adj r s ∧ G.Adj (r, v) (s, w)} = {w | G.Adj (r, v) (s, w)} := by
    ext w
    exact and_iff_right h
  change ∑ w, 1 / (2 * (d : ℝ)) *
    @ite ℝ (H.Adj r s ∧ G.Adj (r, v) (s, w)) (Classical.propDecidable _) 1 0 = _
  rw [← mul_sum]
  refine (congrArg (1 / (2 * (d : ℝ)) * ·) (sum_ite_eq_ncard
    fun w ↦ H.Adj r s ∧ G.Adj (r, v) (s, w))).trans ?_
  rw [hset, linkDegree]
  ring

private theorem dense_block {r s : {r // b r = β}} (h : H.Adj r s) (hrs : (dense G).Adj r s) :
    (block hd G hdeg b H hH β).Dense r s := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := hrs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hxy' : (d : ℝ) ≤ x + y := by exact_mod_cast hxy
  refine ⟨x / (2 * d), y / (2 * d), ?_, fun v _ ↦ ?_, fun w _ ↦ ?_⟩
  · rw [← add_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [nbrMass_block hd hdeg hH h]
    gcongr
    exact hx _
  · rw [nbrMass_block hd hdeg hH h.symm]
    gcongr
    exact hy _

/-- The block has a random independent transversal, for the links of `H`. -/
private theorem hasLaw_block {D : SimpleGraph R} (hD : D ≤ dense G)
    (hDH : D ≤ H) {T : SimpleGraph D.ConnectedComponent} (hT : T.IsAcyclic)
    (hlinks : ∀ r s, H.Adj r s → D.connectedComponentMk r ≠ D.connectedComponentMk s →
      T.Adj (D.connectedComponentMk r) (D.connectedComponentMk s)) :
    (block hd G hdeg b H hH β).HasLaw (Fintype.card {r // b r = β} - 1) := by
  refine MeasuredGraph.hasLaw_of_forest hT (fun r : {r // b r = β} ↦ D.connectedComponentMk r) _
    (fun r s ⟨v, w, _, _, h⟩ hne ↦ hlinks r s h.1 hne) fun r s hrs ↦ ?_
  have hreach := SimpleGraph.ConnectedComponent.exact hrs
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  obtain ⟨s, hs⟩ := s
  change Relation.ReflTransGen D.Adj r s at hreach
  clear hrs
  induction hreach with
  | refl => exact .refl
  | @tail t u _ htu ih =>
    have hbt : b t = β := (hH _ _ (hDH htu)).trans hs
    exact (ih hbt).tail ⟨fun e ↦ htu.ne (congrArg Subtype.val e),
      SimpleGraph.ConnectedComponent.sound htu.reachable,
      dense_block hd hdeg hH (r := ⟨t, hbt⟩) (s := ⟨u, hs⟩) (hDH htu) (hD htu)⟩

end

/-- **The law of a component.** Let `H` be a graph of links inside the blocks, let `D` consist of
dense links of `H`, and let the other links of `H` run along the edges of a forest on the components
of `D`. Then every block has a law as in `IsBlockLaw`, without conflicts on links of `H`, whose
entropy is at least the number of rows times `log d`, plus `2 log 2 - 1`, plus the cost of the
neighbours outside the block. -/
theorem exists_blockLaw [Fintype R] (hd : 0 < d) {G : SimpleGraph (R × Fin (2 * d))}
    (hdeg : ∀ v, degree G v ≤ d) {b : R → B} {H : SimpleGraph R}
    (hH : ∀ r s, H.Adj r s → b r = b s) {D : SimpleGraph R} (hD : D ≤ dense G) (hDH : D ≤ H)
    {T : SimpleGraph D.ConnectedComponent} (hT : T.IsAcyclic)
    (hlinks : ∀ r s, H.Adj r s → D.connectedComponentMk r ≠ D.connectedComponentMk s →
      T.Adj (D.connectedComponentMk r) (D.connectedComponentMk s))
    {t : ℝ} (hlight : ∀ r s, r ≠ s → ¬ H.Adj r s → b r = b s → Light G t r s)
    (β : B) [Nonempty {r // b r = β}] :
    ∃ ν, IsBlockLaw G b (4 ^ Fintype.card {r // b r = β}) t β ν ∧
      Fintype.card {r // b r = β} * log d + (2 * log 2 - 1) +
        (1 - log 2) * ∑ r : {r // b r = β}, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ) ≤
        ∑ x, negMulLog (ν x) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨ρ, hρ, h4, -, hinfo⟩ := hasLaw_block hd hdeg hH (β := β) hD hDH hT hlinks
  set M := block hd G hdeg b H hH β
  set K := Fintype.card {r // b r = β}
  have hK : 1 ≤ K := Fintype.card_pos
  have hprod : ∀ x, M.massProd x = (1 / (2 * d)) ^ K := fun x ↦ by
    simp [MeasuredGraph.massProd, M, block, K]
  have hpos : (0 : ℝ) < (1 / (2 * d)) ^ K := by positivity
  refine ⟨fun x ↦ M.massProd x * ρ x, ⟨fun x ↦ mul_nonneg (M.massProd_nonneg x) (hρ.nonneg x),
    hρ.sum_eq, fun r v ↦ ?_, fun x ↦ ?_, fun x hx r s hrs hadj ↦ ?_⟩, ?_⟩
  · have h := hρ.marginal r fun w ↦ if w = v then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    exact h
  · rw [hprod, ← mul_assoc, ← mul_pow, mul_one_div_cancel (mul_ne_zero two_ne_zero hd'.ne'),
      one_pow, one_mul]
    exact (h4 x).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  · refine hlight r s (fun e ↦ hrs (Subtype.ext e)) (fun h ↦ ?_) (r.2.trans s.2.symm)
    exact hρ.indep x (by rw [hprod]; exact hpos) (right_ne_zero_of_mul hx) r s ⟨h, hadj⟩
  · set S := ∑ r : {r // b r = β}, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ) with hS
    have hconf : 2 * M.conflict ≤ K - S := by
      have h : M.conflict ≤ ∑ r : {r // b r = β}, ∑ v : Fin (2 * d),
          1 / (2 * (d : ℝ)) * (1 / 2 * (1 - (outside G b (r, v) / d : ℝ))) :=
        sum_le_sum fun r _ ↦ sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (degree_block_le hd hdeg hH r v) (M.mass_nonneg r v)
      have hone : ∑ _r : {r // b r = β}, ∑ _v : Fin (2 * d), 1 / (2 * (d : ℝ)) = K := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat, mul_one_div_cancel (show (2 * d : ℝ) ≠ 0 by positivity), mul_one, K]
      have hsplit : 2 * ∑ r : {r // b r = β}, ∑ v : Fin (2 * d),
          1 / (2 * (d : ℝ)) * (1 / 2 * (1 - (outside G b (r, v) / d : ℝ))) = K - S := by
        rw [← hone, hS, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun v _ ↦ by ring
      linarith
    have hent : ∑ x, negMulLog (M.massProd x * ρ x) =
        K * (log 2 + log d) - M.information ρ := by
      have hlog : log ((1 / (2 * d)) ^ K) = -(K * (log 2 + log d)) := by
        rw [log_pow, one_div, log_inv, log_mul two_ne_zero hd'.ne']
        ring
      have hterm : ∀ x, negMulLog (M.massProd x * ρ x) =
          K * (log 2 + log d) * (M.massProd x * ρ x) - M.massProd x * (ρ x * log (ρ x)) := by
        intro x
        rcases eq_or_ne (ρ x) 0 with h0 | h0
        · simp [h0]
        · rw [negMulLog, log_mul (by rw [hprod]; exact hpos.ne') h0, hprod, hlog]
          ring
      simp only [hterm, sum_sub_distrib, ← mul_sum, hρ.sum_eq, mul_one]
      rfl
    have hcast : ((K - 1 : ℕ) : ℝ) = K - 1 := by push_cast [Nat.cast_sub hK]; ring
    rw [hcast] at hinfo
    have h := mul_le_mul_of_nonneg_left hconf
      (show 0 ≤ 1 - log 2 by linarith [log_two_le_one])
    rw [hent]
    linarith

end WeakLinks
