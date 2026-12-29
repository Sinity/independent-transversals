import Weight.Main

/-!
# Transferring estimates for the logarithmic ratio

The gain and loss may be expressions in the split mass and spare capacity
with different coefficients. Neither an activity cutoff nor a particular
choice of estimates enters the transfer.
-/

open Finset Neutral
open Set (left_mem_Icc right_mem_Icc)
open scoped Classical

namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ}

/-- It suffices that the loss vanish whenever the margin vanishes.
This extra condition transfers the case of equality back to activity two. -/
theorem of_gain_loss (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {r gain loss : ℝ} (ht : 0 < act r)
    (hg : gain ≤ ratio G m (1/2)) (hl : ratio G m (1/2) ≤ ratio G m r + loss)
    (hle : loss ≤ gain) (hz : gain = loss → loss ≤ 0) :
    ringZ (Fintype.card R) (act r) * Real.exp (gain - loss) ≤ Z G m (act r) ∧
    (Z G m (act r) = ringZ (Fintype.card R) (act r) ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G m p) := by
  haveI : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  constructor
  · have hb : gain - loss ≤ ratio G m r := by linarith
    rw [ratio] at hb
    rw [← Real.log_le_log_iff (mul_pos (ringZ_pos ht.le) (Real.exp_pos _))
      (Z_pos hG.nonneg ht.le), Real.log_mul (ringZ_pos ht.le).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    linarith
  constructor
  · intro he
    have hr : ratio G m r = 0 := by rw [ratio, he, sub_self]
    have h0 := hz (by linarith)
    have hhalf : 0 ≤ ratio G m (1/2) := ratio_nonneg hG (by norm_num) (by norm_num)
    have heq : ratio G m (1/2) = 0 := by linarith
    rw [ratio, show act (1/2) = 2 by unfold act; norm_num, sub_eq_zero] at heq
    exact (total_ring_eq_iff hG hn two_pos (by norm_num)).mp
      (Real.log_injOn_pos (Z_pos hG.nonneg zero_le_two) (ringZ_pos zero_le_two) heq)
  · intro hp
    have hr := (Total.ringLike_iff hG (by omega) (Fintype.equivFin R)).mpr hp
    unfold Z count ringZ root
    rw [Total.total_eq (Total.same_sys hG (Fintype.equivFin R)) _, hr.Q_eq ht.le,
      Ring.ringQ, show (1 + √(1 + 4 * act r)) / 2 - 1 =
        (√(1 + 4 * act r) - 1) / 2 by ring]

/-- The two existing estimates as inputs to the transfer. -/
theorem transfer_half (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {r : ℝ} (hr : 1/2 ≤ r) (hu : r ≤ 1567/2500) :
    ringZ (Fintype.card R) (act r) * Real.exp (defect G m / 1000) ≤ Z G m (act r) ∧
    (Z G m (act r) = ringZ (Fintype.card R) (act r) ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G m p) := by
  haveI : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have g := ratio_gain hG hn (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [ratio_zero] at g
  norm_num at g
  have hD := defect_nonneg (isSystem_partial hG)
  have hg : 121/12800 * defect G m ≤ ratio G m (1/2) := by linarith
  have hb := of_gain_loss (r := r) hG hn (act_pos (by linarith) (by linarith)) hg
    (ratio_half hG hn hr hu) (by linarith) (by intro; linarith)
  rwa [show 121/12800 * defect G m - (121/12800 - 1/1000) * defect G m =
    defect G m / 1000 by ring] at hb

/-- A loss budget valid also when the final interval is cut short. -/
structure LossOn (G : SimpleGraph (Σ i, L i)) (m : (Σ i, L i) → ℝ)
    (a b cost : ℝ) : Prop where
  ordered : a ≤ b
  nonneg : 0 ≤ cost
  bound : ∀ x, a ≤ x → x ≤ b → ratio G m a ≤ ratio G m x + cost

theorem LossOn.trans {a b c u v : ℝ} (h : LossOn G m a b u) (k : LossOn G m b c v) :
    LossOn G m a c (u + v) where
  ordered := h.ordered.trans k.ordered
  nonneg := add_nonneg h.nonneg k.nonneg
  bound x ha hc := by
    rcases le_total x b with hb | hb
    · linarith [h.bound x ha hb, k.nonneg]
    · linarith [h.bound b h.ordered le_rfl, k.bound x hb hc]

/-- A monotonicity estimate on a single cell, including a possible final cell
obtained by a different derivative bound. -/
theorem LossOn.of_mono {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (h : MonotoneOn (fun x => ratio G m x + c*x) (Set.Icc a b)) :
    LossOn G m a b (c * (b-a)) where
  ordered := hab
  nonneg := mul_nonneg hc (sub_nonneg.mpr hab)
  bound x ha hb := by
    have e : ratio G m a + c*a ≤ ratio G m x + c*x :=
      h ⟨le_rfl, hab⟩ ⟨ha, hb⟩ ha
    linarith [mul_le_mul_of_nonneg_left hb hc]

theorem LossOn.of_cell [Nonempty R] (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {lo hi v b M h γ c : ℝ} {d κ U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d κ U T K q V)
    (hc : M*v ≤ c*lo) (hc0 : 0 ≤ c) :
    LossOn G m lo hi (c * defect G m * (hi-lo)) :=
  LossOn.of_mono C.lt (mul_nonneg hc0 (defect_nonneg (isSystem_partial hG)))
    (ratio_loss hG hn C hc)

/-- Convert any assembled loss budget into a result on an activity interval. -/
theorem LossOn.transfer (hG : IsSystem G m) (hn : 3 ≤ Fintype.card R)
    {b gain loss t : ℝ} (hl : LossOn G m (1/2) b loss) (hb : b < 1)
    (hg : gain ≤ ratio G m (1/2)) (hle : loss ≤ gain) (hz : gain = loss → loss ≤ 0)
    (ht : 2 ≤ t) (hu : t ≤ act b) :
    ringZ (Fintype.card R) t * Real.exp (gain - loss) ≤ Z G m t ∧
    (Z G m t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G m p) := by
  have hp : 0 < t := by linarith
  obtain ⟨r, hr, h1, he⟩ := exists_act hp
  have hx : ∃ x, 1/2 ≤ x ∧ x ≤ b ∧ act x = t := by
    rcases le_total r b with h | h
    · exact ⟨r, half_le h1 (he.symm ▸ ht), h, he⟩
    · have hba := act_mono (by linarith [hl.ordered] : 0 ≤ b) h h1
      exact ⟨b, hl.ordered, le_rfl, le_antisymm (hba.trans_eq he) hu⟩
  obtain ⟨x, h0, hx, rfl⟩ := hx
  exact of_gain_loss hG hn hp hg (hl.bound x h0 hx) hle hz

end Weight
