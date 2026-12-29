import Weight.FinalGraph
import Weight.FinalScalar

/-! # The common defect bound and the simultaneous induction -/

open Finset Neutral FreeLabel
open scoped Classical
noncomputable section

namespace Weight
open FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G H : SimpleGraph (Σ i, L i)} {μ e : (Σ i, L i) → ℝ}
  {m : ℕ} {r z : ℝ} {A : Finset R}

namespace Final

theorem source_mass (hm : ∀ v, 0 ≤ μ v) :
    ∑ y, μ y * (1 - ∑ i, (mark (nbr G y) μ i)^2) ≤ defect G μ := by
  rw [defect, splitMass, spareMass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  let u := mark (nbr G y) μ
  have hp : pairs univ u = (∑ i, u i)^2 - ∑ i, (u i)^2 := by
    rw [pairs, sq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add univ u (mem_univ i)]
    ring
  change μ y * (1-∑ i, (u i)^2) ≤ μ y * pairs univ u + 2 * (μ y * (1-∑ i, u i))
  rw [hp]
  nlinarith only [mul_nonneg (hm y) (sq_nonneg (1-∑ i, u i))]

theorem sum_step (hG : IsSystem G μ) (hm : 1 ≤ m)
    (he : ∀ y, 0 ≤ e y ∧ e y ≤ cap m)
    (hs : ∑ y, μ y * e y ≤ totalCap m * defect G μ) :
    ∑ y, μ y * advance G μ e m y ≤ totalCap (m+1) * defect G μ := by
  have h := isSystem_partial hG
  have hc := sum_marks_defect h (fun y => (he y).1) (fun y => (he y).2)
  calc
    _ ≤ ∑ y, μ y * charge (source (m+1)) (mark (nbr G y) μ) (err (off (nbr G y) μ) e) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (h.nonneg y)
    _ = 4/10 * (∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i) +
        source (m+1) * (∑ y, μ y * (1 - ∑ i, (mark (nbr G y) μ i)^2)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by unfold charge; ring
    _ ≤ 4/10 * (totalCap m * defect G μ + cap m * defect G μ) +
          source (m+1) * defect G μ :=
      add_le_add (mul_le_mul_of_nonneg_left (hc.trans (add_le_add hs le_rfl)) (by norm_num))
        (mul_le_mul_of_nonneg_left (source_mass hG.nonneg) (source_nonneg _))
    _ = (4/10 * (totalCap m + cap m) + source (m+1)) * defect G μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (total_step hm) (defect_nonneg h)

/-- The graph induction before replacing the finite-size budget by 1.814. -/
theorem induction_bound (B : Bounds z) (h : Range r z) (hG : IsSystem G μ) (hm : 1 ≤ m) :
    ∃ e, Control G μ r z m e ∧ ∑ y, μ y * e y ≤ totalCap m * defect G μ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨_, control_one h hG, by simp [totalCap]⟩
  | succ m hm ih =>
    obtain ⟨e,he,hs⟩ := ih
    exact ⟨_, he.step B h hG hm, sum_step hG hm he.bounded hs⟩

/-- Unnormalized form. Neither the marked mass nor any label mass needs
to be strictly positive. -/
theorem Control.counts (c : Control G μ r z m e) (h : Range r z) (hG : IsSystem G μ)
    (y : Σ i, L i) (hH : H ≤ G) (hA : #A = m) (hy : y.1 ∉ A) :
    let Q := FreeLabel.count H μ (fun _ => z) A
    let Y := FreeLabel.count H (off (nbr G y) μ) (fun _ => z) A
    rho m * Q ≤ Y ∧ ref r m * Q - Y ≤ e y * (z*Q + 2*Y) := by
  let D := FreeLabel.count H μ (fun _ => z) A
  let F := FreeLabel.count H (off (nbr G y) μ) (fun _ => z) A
  have hD : 0 < D := count_pos hG.nonneg (fun _ => h.zpos) _
  have hF : 0 < F := count_pos (off_nonneg hG.nonneg _) (fun _ => h.zpos) _
  obtain ⟨hl,he⟩ := c.avoids y H hH A hA hy
  change f z (ref r m) (F/D) ≤ e y at he
  refine ⟨(le_div_iff₀ hD).mp hl, ?_⟩
  have hz := h.zpos
  rw [f, div_le_iff₀ (by positivity)] at he
  have ht := mul_le_mul_of_nonneg_right he hD.le
  change ref r m * D - F ≤ e y * (z*D+2*F)
  rwa [sub_mul, div_mul_cancel₀ _ hD.ne', mul_assoc (e y), add_mul,
    mul_assoc 2, div_mul_cancel₀ _ hD.ne'] at ht

end Final

open Final

/-- A common capped vector controls every row-deleted subproblem,
including for numbers of rows beyond the size of the system. -/
theorem final_err (hG : IsSystem G μ)
    (hl : 627973/1000000 ≤ r) (hu : r ≤ 63/100) (hm : 1 ≤ m) :
    ∃ e, Control G μ r (1/act r) m e ∧ ∑ y, μ y * e y ≤ 1814/1000 * defect G μ := by
  have h := range_act hl hu
  obtain ⟨e,he,ht⟩ := induction_bound (inputs h.low h.high) h hG hm
  exact ⟨e,he,ht.trans (mul_le_mul_of_nonneg_right (total_le m) (defect_nonneg (isSystem_partial hG)))⟩

end Weight
