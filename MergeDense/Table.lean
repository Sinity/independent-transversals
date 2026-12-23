module

public import MergeDense.Links
public import MergeDense.Stage
import MergeDense.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The costs of merges

Which merges exist, and at what cost, for two current rows with a complete or a dense link.
-/

@[expose] public section

namespace MergeDense.Internal

open Finset
open scoped Classical

variable {R X : Type*} [Fintype X] {E : X → X → Prop}

/-- The link between two rows is dense: the least masses of neighbours in the other row have sum at
least `1`. -/
def Dense (E : X → X → Prop) (S : Stage R X) (M Q : R) : Prop :=
  ∃ x y : ℝ, 1 ≤ x + y ∧ (∀ v, S.mass M v ≠ 0 → x ≤ nbr E S.mass v Q) ∧
    ∀ w, S.mass Q w ≠ 0 → y ≤ nbr E S.mass w M

/-- `1` for a conflict and `0` otherwise. -/
noncomputable def hit (E : X → X → Prop) (v w : Set X) : ℝ := if Conflict E v w then 1 else 0

theorem sum_mul_hit (m : R → Set X → ℝ) (v : Set X) (s : R) :
    ∑ w, m s w * hit E v w = nbr E m v s := by
  simp only [hit, nbr, mul_ite, mul_one, mul_zero]

theorem conflicts_eq (m : R → Set X → ℝ) (M Q : R) :
    conflicts (m M) (m Q) (hit E) = ∑ v, m M v * nbr E m v Q := by
  simp only [conflicts, mul_assoc, ← mul_sum, sum_mul_hit]

omit [Fintype X] in
/-- The cut condition for the pairs without conflict. -/
theorem cut_of_conflict {μ ν : Set X → ℝ} {γ φ : ℝ}
    (h : ∀ U W : Finset (Set X), ∑ v ∈ U, μ v + ∑ w ∈ W, ν w - 2 ≤
      γ * (∑ v ∈ U, ∑ w ∈ W, if Conflict E v w then 0 else μ v * ν w) + φ) :
    Cut μ ν (hit E) γ φ := fun U W ↦ by
  refine (h U W).trans_eq ?_
  simp only [mul_sum]
  congr 1
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
  unfold hit
  split_ifs <;> simp

section

variable (hE : ∀ a b, E a b → E b a) {r₀ : R} {S : Stage R X} (h : S.Valid E r₀) {M Q : R}
  (hM : M ∈ S.rows) (hQ : Q ∈ S.rows) (hMQ : M ≠ Q)
include hE h hM hQ hMQ

omit h hM hQ hMQ in
theorem sum_mul_hit' (w : Set X) : ∑ v, S.mass M v * hit E v w = nbr E S.mass w M := by
  rw [← sum_mul_hit]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [hit, conflict_comm hE v w]

/-- Two current rows satisfy the conditions of `IsLink`. -/
theorem isLink : IsLink (S.mass M) (S.mass Q) (hit E) := by
  have hle : ∀ {r s}, r ∈ S.rows → s ∈ S.rows → r ≠ s → ∀ v, S.mass r v ≠ 0 →
      nbr E S.mass v s ≤ 1 := fun {r s} hr hs hrs v hv ↦
    (single_le_sum (f := fun s ↦ nbr E S.mass v s)
      (fun s _ ↦ nbr_nonneg h.mass_nonneg v s) (mem_erase.mpr ⟨hrs.symm, hs⟩)).trans
      (h.degree r hr v hv)
  refine ⟨h.mass_nonneg M, h.mass_nonneg Q, fun v w ↦ ?_, fun v w ↦ ?_, h.mass_sum M, h.mass_sum Q,
    fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · unfold hit; split_ifs <;> norm_num
  · unfold hit; split_ifs <;> norm_num
  · rw [sum_mul_hit]
    exact hle hM hQ hMQ v hv
  · rw [sum_mul_hit' hE]
    exact hle hQ hM hMQ.symm w hw

omit hE in
/-- In a dense link, two labels have neighbours of mass at most `1` in the other rows. -/
theorem Dense.sum_nbr_le (hd : Dense E S M Q) {v w : Set X} (hv : S.mass M v ≠ 0)
    (hw : S.mass Q w ≠ 0) : ∑ s ∈ (S.rows.erase Q).erase M, nbr E S.mass (v ∪ w) s ≤ 1 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hd
  have h1 := h.degree M hM v hv
  have h2 := h.degree Q hQ w hw
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hMQ.symm, hQ⟩), erase_right_comm] at h1
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hMQ, hM⟩)] at h2
  have h3 := sum_le_sum fun s (_ : s ∈ (S.rows.erase Q).erase M) ↦
    nbr_union_le (E := E) h.mass_nonneg v w s
  rw [sum_add_distrib] at h3
  linarith [hx v hv, hy w hw]

omit hE in
/-- **From cuts to merges**, for a dense link. -/
theorem Dense.exists_merge (hd : Dense E S M Q) {φ g : ℝ} (hφ : 0 ≤ φ) (hg : 0 ≤ g)
    (hcost : φ + g ≤ (∑ v, S.mass M v * nbr E S.mass v Q) - 1)
    (hcut : Cut (S.mass M) (S.mass Q) (hit E) (2 ^ g) φ) :
    ∃ S', MergesWith E M Q φ g S S' := by
  have hc : ∀ v w, (2 : ℝ) ^ g * (S.mass M v * S.mass Q w * (1 - hit E v w)) =
      if Conflict E v w then 0 else 2 ^ g * (S.mass M v * S.mass Q w) := fun v w ↦ by
    unfold hit
    split_ifs <;> simp
  obtain ⟨τ, hτ, hτM, hτQ, hexc⟩ := exists_coupling (h.mass_nonneg M) (h.mass_nonneg Q)
    (c := fun v w ↦ (2 : ℝ) ^ g * (S.mass M v * S.mass Q w * (1 - hit E v w)))
    (fun v w ↦ by
      rw [hc]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (mul_nonneg (h.mass_nonneg _ _) (h.mass_nonneg _ _)))
    (h.mass_sum M) (h.mass_sum Q) hcut
  simp only [hc] at hexc
  refine ⟨⟨_, _, _, _⟩, hφ, hg, hcost, τ, hτ, hτM, hτQ, fun v w hvw ↦ ?_, hexc, rfl, rfl, rfl, rfl⟩
  refine hd.sum_nbr_le h hM hQ hMQ (fun hv ↦ hvw ?_) fun hw ↦ hvw ?_
  · exact (sum_eq_zero_iff_of_nonneg fun w _ ↦ hτ v w).mp ((hτM v).trans hv) w (mem_univ w)
  · exact (sum_eq_zero_iff_of_nonneg fun v _ ↦ hτ v w).mp ((hτQ w).trans hw) v (mem_univ v)

theorem Dense.one_le (hd : Dense E S M Q) : 1 ≤ ∑ v, S.mass M v * nbr E S.mass v Q := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hd
  rw [← conflicts_eq]
  refine (isLink hE h hM hQ hMQ).one_le_conflicts hxy (fun v hv ↦ ?_) fun w hw ↦ ?_
  · rw [sum_mul_hit]
    exact hx v hv
  · rw [sum_mul_hit' hE]
    exact hy w hw

/-- **A regular link** has cost `0`. -/
theorem exists_merge_of_regular {x : ℝ} (hx2 : 1 / 2 ≤ x)
    (hx : ∀ v, S.mass M v ≠ 0 → nbr E S.mass v Q = x)
    (hy : ∀ w, S.mass Q w ≠ 0 → nbr E S.mass w M = x) : ∃ S', MergesWith E M Q 0 0 S S' := by
  have hd : Dense E S M Q := ⟨x, x, by linarith, fun v hv ↦ (hx v hv).ge, fun w hw ↦ (hy w hw).ge⟩
  refine hd.exists_merge h hM hQ hMQ le_rfl le_rfl
    (by linarith [hd.one_le hE h hM hQ hMQ]) ?_
  rw [Real.rpow_zero]
  exact (isLink hE h hM hQ hMQ).cut_of_eq (fun v hv ↦ (sum_mul_hit _ _ _).trans (hx v hv))
    fun w hw ↦ (sum_mul_hit' hE w).trans (hy w hw)

/-- **A dense link with degrees at most `2 √2 - 2`** has cost `0`. -/
theorem Dense.exists_merge_of_le (hd : Dense E S M Q)
    (hx : ∀ v, S.mass M v ≠ 0 → nbr E S.mass v Q ≤ 2 * √2 - 2)
    (hy : ∀ w, S.mass Q w ≠ 0 → nbr E S.mass w M ≤ 2 * √2 - 2) :
    ∃ S', MergesWith E M Q 0 0 S S' := by
  refine hd.exists_merge h hM hQ hMQ le_rfl le_rfl
    (by linarith [hd.one_le hE h hM hQ hMQ]) ?_
  rw [Real.rpow_zero]
  exact (isLink hE h hM hQ hMQ).cut_of_le (fun v hv ↦ (sum_mul_hit _ _ _).trans_le (hx v hv))
    fun w hw ↦ (sum_mul_hit' hE w).trans_le (hy w hw)

/-- **Any dense link** has a merge with density `1` whose loss is the largest violation of the cut
condition. This loss is at most `1 / 4`. -/
theorem Dense.exists_merge_of_dense (hd : Dense E S M Q) :
    ∃ φ ≤ (1 / 4 : ℝ), (∀ ψ, Cut (S.mass M) (S.mass Q) (hit E) 1 ψ → φ ≤ ψ) ∧
      ∃ S', MergesWith E M Q φ 0 S S' := by
  have h1 := hd.one_le hE h hM hQ hMQ
  have h2 := (isLink hE h hM hQ hMQ).cut_min
    (h1.trans_eq (conflicts_eq S.mass M Q).symm)
  rw [conflicts_eq] at h2
  let f (p : Finset (Set X) × Finset (Set X)) : ℝ :=
    ∑ v ∈ p.1, S.mass M v + ∑ w ∈ p.2, S.mass Q w - 2 -
      ∑ v ∈ p.1, ∑ w ∈ p.2, 1 * (S.mass M v * S.mass Q w * (1 - hit E v w))
  have hle : univ.sup' univ_nonempty f ≤
      min (1 / 4) ((∑ v, S.mass M v * nbr E S.mass v Q) - 1) :=
    sup'_le _ _ fun p _ ↦ sub_le_iff_le_add'.mpr (h2 p.1 p.2)
  have h0 : 0 ≤ univ.sup' univ_nonempty f := by
    refine le_trans (le_of_eq ?_) (le_sup' f (mem_univ (univ, ∅)))
    simp [f, h.mass_sum M]
  refine ⟨_, hle.trans (min_le_left _ _),
    fun ψ hψ ↦ sup'_le _ _ fun p _ ↦ sub_le_iff_le_add'.mpr (hψ p.1 p.2),
    hd.exists_merge h hM hQ hMQ h0 le_rfl ?_ fun U W ↦ ?_⟩
  · rw [add_zero]
    exact hle.trans (min_le_right _ _)
  · rw [Real.rpow_zero]
    exact sub_le_iff_le_add'.mp (le_sup' f (mem_univ (U, W)))

/-- **Labels of mass `1 / d` with `d ≤ 3`**: a dense link has a merge without loss whose density is
at most `2 ^ (E - 1)`, where `E` is the mass of its conflicts. -/
theorem Dense.exists_merge_of_le_three (hd : Dense E S M Q) {d : ℕ} (hd0 : 0 < d) (hd3 : d ≤ 3)
    (hm : ∀ v, S.mass M v = 0 ∨ S.mass M v = 1 / d)
    (hm' : ∀ w, S.mass Q w = 0 ∨ S.mass Q w = 1 / d) :
    ∃ S', MergesWith E M Q 0 ((∑ v, S.mass M v * nbr E S.mass v Q) - 1) S S' := by
  have h1 := hd.one_le hE h hM hQ hMQ
  refine hd.exists_merge h hM hQ hMQ le_rfl (by linarith) (zero_add _).le ?_
  obtain ⟨x, y, hxy, hx, hy⟩ := hd
  rw [← conflicts_eq]
  exact (isLink hE h hM hQ hMQ).cut_two_rpow hd0 hd3 hm hm' hxy
    (fun v hv ↦ (hx v hv).trans_eq (sum_mul_hit _ _ _).symm)
    fun w hw ↦ (hy w hw).trans_eq (sum_mul_hit' hE w).symm

/-- **A complete link** has cost `0`. -/
theorem exists_merge_of_complete {U W : Finset (Set X)} (hU : ∑ v ∈ U, S.mass M v = 1)
    (hW : ∑ w ∈ W, S.mass Q w = 1)
    (hUW : ∀ v ∈ U, ∀ w ∈ W, S.mass M v ≠ 0 → S.mass Q w ≠ 0 → Conflict E v w) :
    ∃ S', MergesWith E M Q 0 0 S S' := by
  have hm := h.mass_nonneg
  -- The labels of the link have no other neighbours.
  have side : ∀ {M Q : R}, M ∈ S.rows → Q ∈ S.rows → M ≠ Q → ∀ {U W : Finset (Set X)},
      ∑ w ∈ W, S.mass Q w = 1 →
      (∀ v ∈ U, ∀ w ∈ W, S.mass M v ≠ 0 → S.mass Q w ≠ 0 → Conflict E v w) →
      ∀ v ∈ U, S.mass M v ≠ 0 → nbr E S.mass v Q = 1 ∧
        (∀ w ∉ W, S.mass Q w ≠ 0 → ¬ Conflict E v w) ∧
        ∑ s ∈ (S.rows.erase M).erase Q, nbr E S.mass v s = 0 := by
    intro M Q hM hQ hMQ U W hW hUW v hv hv0
    have h1 : 1 = ∑ w ∈ W, if Conflict E v w then S.mass Q w else 0 := by
      rw [← hW]
      refine sum_congr rfl fun w hw ↦ ?_
      by_cases hw0 : S.mass Q w = 0
      · simp [hw0]
      · rw [ite_eq_left (hUW v hv w hw hv0 hw0)]
    have h2 : nbr E S.mass v Q = 1 + ∑ w ∈ Wᶜ, if Conflict E v w then S.mass Q w else 0 := by
      conv_rhs => rw [h1]
      rw [sum_add_sum_compl, nbr]
    have h3 : ∀ w ∈ Wᶜ, 0 ≤ if Conflict E v w then S.mass Q w else 0 := fun w _ ↦ by
      split_ifs
      exacts [hm Q w, le_rfl]
    have h4 := h.degree M hM v hv0
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hMQ.symm, hQ⟩), h2] at h4
    have h5 : 0 ≤ ∑ s ∈ (S.rows.erase M).erase Q, nbr E S.mass v s :=
      sum_nonneg fun s _ ↦ nbr_nonneg hm v s
    have h6 := sum_nonneg h3
    have h7 : ∑ w ∈ Wᶜ, (if Conflict E v w then S.mass Q w else 0) = 0 := by linarith
    refine ⟨by rw [h2, h7, add_zero], fun w hw hw0 hc ↦ hw0 ?_, by linarith⟩
    have h8 := (sum_eq_zero_iff_of_nonneg h3).mp h7 w (mem_compl.mpr hw)
    rwa [ite_eq_left hc] at h8
  have hUW' : ∀ w ∈ W, ∀ v ∈ U, S.mass Q w ≠ 0 → S.mass M v ≠ 0 → Conflict E w v :=
    fun w hw v hv hw0 hv0 ↦ (conflict_comm hE _ _).mp (hUW v hv w hw hv0 hw0)
  have hsU := side hM hQ hMQ hW hUW
  have hsW := side hQ hM hMQ.symm hU hUW'
  have hUc : ∑ v ∈ Uᶜ, S.mass M v = 1 := by linarith [sum_add_sum_compl U (S.mass M), h.mass_sum M]
  have hWc : ∑ w ∈ Wᶜ, S.mass Q w = 1 := by linarith [sum_add_sum_compl W (S.mass Q), h.mass_sum Q]
  let τ (v w : Set X) : ℝ := if (v ∈ U ↔ w ∈ W) then 0 else S.mass M v * S.mass Q w
  have hτ0 : ∀ v w, 0 ≤ τ v w := fun v w ↦ by
    dsimp only [τ]
    split_ifs
    exacts [le_rfl, mul_nonneg (hm _ _) (hm _ _)]
  have hτ1 : ∀ {v w}, τ v w ≠ 0 → S.mass M v ≠ 0 ∧ S.mass Q w ≠ 0 ∧ ¬(v ∈ U ↔ w ∈ W) :=
    fun {v w} hvw ↦ by
      dsimp only [τ] at hvw
      split_ifs at hvw with h1
      · exact absurd rfl hvw
      · exact ⟨left_ne_zero_of_mul hvw, right_ne_zero_of_mul hvw, h1⟩
  have hcost : 1 ≤ ∑ v, S.mass M v * nbr E S.mass v Q := by
    rw [← hU]
    refine le_trans (le_of_eq (sum_congr rfl fun v hv ↦ ?_)) (sum_le_univ_sum_of_nonneg
      (s := U) fun v ↦ mul_nonneg (hm M v) (nbr_nonneg hm v Q))
    by_cases hv0 : S.mass M v = 0
    · rw [hv0, zero_mul]
    · rw [(hsU v hv hv0).1, mul_one]
  refine ⟨⟨_, _, _, _⟩, le_rfl, le_rfl, by linarith, τ, hτ0, fun v ↦ ?_, fun w ↦ ?_,
    fun v w hvw ↦ ?_, ?_, rfl, rfl, rfl, rfl⟩
  · by_cases hv : v ∈ U
    · simp only [τ, hv, true_iff]
      rw [← sum_add_sum_compl W, sum_eq_zero fun w hw ↦ ite_eq_left hw, zero_add,
        sum_congr rfl fun w hw ↦ ite_eq_right (mem_compl.mp hw), ← mul_sum, hWc, mul_one]
    · simp only [τ, hv, false_iff, ite_not]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, hW, mul_one]
  · by_cases hw : w ∈ W
    · simp only [τ, hw, iff_true]
      rw [← sum_add_sum_compl U, sum_eq_zero fun v hv ↦ ite_eq_left hv, zero_add,
        sum_congr rfl fun v hv ↦ ite_eq_right (mem_compl.mp hv), ← sum_mul, hUc, one_mul]
    · simp only [τ, hw, iff_false, ite_not]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, hU, one_mul]
  · obtain ⟨hv0, hw0, hvw'⟩ := hτ1 hvw
    have h1 := sum_le_sum fun s (_ : s ∈ (S.rows.erase Q).erase M) ↦
      nbr_union_le (E := E) hm v w s
    rw [sum_add_distrib] at h1
    have h2 := h.degree M hM v hv0
    have h3 := h.degree Q hQ w hw0
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hMQ.symm, hQ⟩), erase_right_comm] at h2
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hMQ, hM⟩)] at h3
    have h4 := nbr_nonneg (E := E) hm v Q
    have h5 := nbr_nonneg (E := E) hm w M
    by_cases hv : v ∈ U
    · have h6 := (hsU v hv hv0).2.2
      rw [erase_right_comm] at h6
      linarith
    · have hw : w ∈ W := by
        by_contra hw
        exact hvw' (iff_of_false hv hw)
      have h6 := (hsW w hw hw0).2.2
      linarith
  · refine le_of_eq (sum_eq_zero fun v _ ↦ sum_eq_zero fun w _ ↦ max_eq_left ?_)
    rw [Real.rpow_zero, one_mul]
    by_cases hvw : τ v w = 0
    · rw [hvw]
      split_ifs
      · simp
      · linarith [mul_nonneg (hm M v) (hm Q w)]
    · obtain ⟨hv0, hw0, hvw'⟩ := hτ1 hvw
      have hc : ¬ Conflict E v w := by
        by_cases hv : v ∈ U
        · exact (hsU v hv hv0).2.1 w (fun hw ↦ hvw' (iff_of_true hv hw)) hw0
        · have hw : w ∈ W := by
            by_contra hw
            exact hvw' (iff_of_false hv hw)
          exact fun hc ↦ (hsW w hw hw0).2.1 v hv hv0 ((conflict_comm hE _ _).mp hc)
      rw [ite_eq_right hc]
      simp only [τ, hvw', ite_false, sub_self, le_refl]

end

end MergeDense.Internal
