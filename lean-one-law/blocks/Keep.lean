import Step

/-!
# The invariants after one round
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Proc R V L J}
namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T) {x : V → R → L}
include I hi

/-- new usable words were usable -/
lemma usable_old (hq : ∀ v, P.q s i v (x v) ≠ 0) {C : Finset R} {z : R → L}
    (h : Usable ((P.step s i x).A (i + 1)) (P.step s i x).w (P.step s i x).c C z) :
    Usable (s.A i) s.w s.c C z := by
  intro r hr
  obtain ⟨h1, h2⟩ := h r hr
  constructor
  · intro hA
    have hA' := State.mem_A.1 hA
    rw [h1 ((mem_A' hi).2 (Or.inl hA')), step_w, ite_eq_right (by omega)]
  · intro hA
    by_cases hn : r ∈ (P.step s i x).A (i + 1)
    · have h3 := h1 hn
      rcases (mem_A' hi).1 hn with h4 | h4
      · exact absurd (State.mem_A.2 h4) hA
      · rw [h3, step_w, ite_eq_left h4.1]
        exact I.q_alive (hq _) (mem_act.2 ⟨rfl, h4.1⟩)
    · exact (c_of_new (h2 hn)).1

lemma tested_new (hq : ∀ v, P.q s i v (x v) ≠ 0) {v : V} (h1 : ¬ P.E1 s i v x) (j : Option J)
    (h : P.S.Tested (s.A i) s.w s.c (P.Bl v) (P.tf v j) (P.a.err i)) :
    P.S.Tested ((P.step s i x).A (i + 1)) (P.step s i x).w (P.step s i x).c (P.Bl v) (P.tf v j)
      (P.a.err (i + 1)) := by
  intro r hr hrA C hC hrC z hz
  have hz' := I.usable_old hi hq hz
  have hρ : i ≤ s.ρ r := by
    by_contra h'
    exact hrA ((mem_A' hi).2 (Or.inl (not_le.1 h')))
  have h2 := h r hr (fun h' => by have := State.mem_A.1 h'; omega) C hC hrC z hz'
  have h3 : |P.TS (P.step s i x).c r C (P.tf v j) z - P.TS s.c r C (P.tf v j) z|
      ≤ P.a.lam * P.a.ε := by
    by_contra h'
    exact h1 ⟨r, hr, hρ, C, hC, hrC, z, hz', j, not_le.1 h'⟩
  rw [P.a.err_succ]
  have := abs_sub_le (P.TS (P.step s i x).c r C (P.tf v j) z) (P.TS s.c r C (P.tf v j) z)
    (P.S.M C (P.tf v j) z)
  change |P.TS s.c r C (P.tf v j) z - _| ≤ _ at h2
  change |P.TS (P.step s i x).c r C (P.tf v j) z - _| ≤ _
  linarith

lemma vl_new0 (r : R) (t : L) : 0 ≤ P.vl (P.step s i x) (i + 1) r t :=
  add_nonneg (div_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.φ0 _ y) zero_le_one) _ _)
    (P.S.M_nonneg (P.φ0 _) _ _)) (P.a.ξ0 _)

/-- hits are what the graph says -/
lemma hb_of {r r' : R} {t : L} (hr : i ≤ s.ρ r) (ht : s.c r t ≠ 0) (hr' : s.ρ r' = i)
    (hc : s.c r' (x (P.β r') r') ≠ 0) (hX : P.X r t r' (x (P.β r') r')) :
    P.hb s i (P.β r') (x (P.β r')) r t :=
  ⟨hr, ht, r', mem_act.2 ⟨rfl, hr'⟩, hc, hX⟩

/-- **One round keeps the invariants.** -/
theorem next (hq : ∀ v, P.q s i v (x v) ≠ 0) (h1 : ∀ v, ¬ P.E1 s i v x)
    (h2 : ∀ v, ¬ P.E2 s i v x) (h3 : ∀ v, ¬ P.E3 s i v x) : P.Inv (i + 1) (P.step s i x) := by
  have e0 := P.a.ε0
  have hD := P.a.D1
  have al : ∀ r, s.ρ r = i → s.c r (x (P.β r) r) ≠ 0 := fun r hr =>
    I.q_alive (hq _) (mem_act.2 ⟨rfl, hr⟩)
  have cf : ∀ r t, i ≤ s.ρ r → (P.step s i x).c r t ≠ 0 →
      (P.step s i x).c r t = s.c r t / P.PN s i r t := fun r t hr ht => by
    rw [step_c, ind_true (c_of_new ht).2, mul_one]
  have filled : ∀ r, (P.step s i x).ρ r < i + 1 →
      s.ρ r < i ∨ s.ρ r = i ∧ ¬ P.rej s i x (P.β r) := fun r hr =>
    (mem_A' hi).1 (State.mem_A.2 hr)
  -- the filled labels of a block that was filled in this round are not in conflict
  have key : ∀ r r', s.ρ r = i → s.ρ r' = i → ¬ P.rej s i x (P.β r) →
      P.rk (P.β r') < P.rk (P.β r) → ¬ P.X r (x (P.β r) r) r' (x (P.β r') r') := by
    intro r r' a1 a2 a3 a4 hX
    exact a3 ⟨⟨r, mem_act.2 ⟨rfl, a1⟩, P.β r', a4, I.hb_of hi a1.ge (al r a1) a2 (al r' a2) hX⟩,
      I.cp_le hi (h1 _)⟩
  refine ⟨I.c0' hi, ?_, ?_, fun v => ?_, fun v j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_,
    fun v => ?_⟩
  · -- lower bound of the weights
    intro r t hr ht
    have hr' := old_of_new hr
    have hc := (c_of_new ht).1
    refine (I.clo r t hr' hc).trans ?_
    rw [cf r t hr' ht]
    refine mul_le_mul_of_nonneg_left ?_ (P.S.α0 r t)
    rw [le_div_iff₀ (I.PN_pos hi hr' hc)]
    exact mul_le_of_le_one_right (I.c0 r t) (I.PN1 hi r t)
  · -- upper bound of the weights
    intro r t hr
    have hr' := old_of_new hr
    by_cases ht : (P.step s i x).c r t = 0
    · rw [ht, mul_zero]; exact P.a.kap_nonneg hi _
    · have hc := (c_of_new ht).1
      have hP := (I.PN_ge hi hr' hc).2
      rw [cf r t hr' ht, ← mul_div_assoc, div_le_iff₀ (I.PN_pos hi hr' hc)]
      refine (I.chi r t hr').trans ?_
      have s0 := P.a.σ_pos hi.le
      have s1 := P.a.σ_pos (Nat.succ_le_of_lt hi)
      have k0 := P.a.kap_nonneg (Nat.succ_le_of_lt hi) (P.θ r t)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hP k0)
      unfold Cst.kap
      have s1' : 0 < P.a.σ (i + 1) := s1
      rw [Real.div_rpow s1'.le s0.le, Real.rpow_neg s1'.le, Real.rpow_neg s0.le]
      have := (Real.rpow_pos_of_pos s1' (P.θ r t + P.a.ζ)).ne'
      have := (Real.rpow_pos_of_pos s0 (P.θ r t + P.a.ζ)).ne'
      field_simp
  · exact I.tested_new hi hq (h1 v) Option.none (I.t1 v)
  · exact I.tested_new hi hq (h1 v) (some j) (I.tst v j)
  · -- loads
    intro j r t hj hjT hr ht
    have hr' := old_of_new hr
    have hc := (c_of_new ht).1
    have hE := h2 (P.β r)
    have b1 : P.QN s i x j r t ≤ P.QQ s i j r t + P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D := by
      by_contra h'
      exact hE ⟨r, mem_Bl.2 rfl, hr', t, hc, j, mem_Ioo.2 ⟨hj, hjT⟩, not_le.1 h'⟩
    have b2 := I.Q j r t (by omega) hjT hr' hc
    have b3 : P.QQ (P.step s i x) (i + 1) j r t ≤ P.QN s i x j r t := by
      refine sum_le_sum fun r' _ => sum_le_sum fun t' _ =>
        mul_le_mul_of_nonneg_right (ind_mono ?_) (I.vl_new0 hi _ _)
      rintro ⟨a1, a2, a3⟩
      refine ⟨?_, (c_of_new a2).1, a3⟩
      rw [step_ρ] at a1
      split_ifs at a1 with h'
      · omega
      · exact a1
    have b4 : P.a.zz (i + 1) = P.a.zz i + P.a.ζ / 20 * P.a.ε := by
      unfold Cst.zz; push_cast; ring
    rw [b4]
    nlinarith
  · -- left over neighbours
    intro r t hr ht
    have hr' := old_of_new hr
    have hc := (c_of_new ht).1
    have b1 : P.ON s i x r t ≤ P.OO s i r t + P.a.ε * (P.a.p * P.a.D) := by
      by_contra h'
      exact h3 (P.β r) ⟨r, mem_Bl.2 rfl, hr', t, hc, not_le.1 h'⟩
    have b2 := I.O r t hr' hc
    have b3 : P.OO (P.step s i x) (i + 1) r t ≤ P.ON s i x r t := by
      refine sum_le_sum fun r' _ => sum_le_sum fun t' _ => ?_
      by_cases h : i + 1 ≤ (P.step s i x).ρ r' ∧ (P.step s i x).c r' t' ≠ 0 ∧ P.X r t r' t'
      · rw [ind_true h, ind_true ⟨old_of_new h.1, (c_of_new h.2.1).1, h.2.2⟩]
        unfold wo; rw [ite_eq_left h.1]
      · rw [ind_false h, zero_mul]
        exact mul_nonneg (ind_nonneg _) (wo0 _ _ _)
    push_cast
    linarith
  · -- local degrees
    intro r t r' hr ht hr'
    refine le_trans (sum_le_sum fun t' _ => ind_mono fun h => ⟨(c_of_new h.1).1, h.2⟩)
      (I.deg r t r' (old_of_new hr) (c_of_new ht).1 (old_of_new hr'))
  · intro r t hr ht
    refine le_trans (sum_le_sum fun r' _ => sum_le_sum fun t' _ =>
      ind_mono fun h => ⟨old_of_new h.1, (c_of_new h.2.1).1, h.2.2⟩)
      (I.tot r t (old_of_new hr) (c_of_new ht).1)
  · -- filled labels are compatible
    intro r r' hr hr'
    rcases filled r hr with a1 | a1 <;> rcases filled r' hr' with a2 | a2
    · rw [step_w, step_w, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact I.fil r r' a1 a2
    · rw [step_w, step_w, ite_eq_right (by omega), ite_eq_left a2.1]
      exact I.fal r r' _ a1 a2.1.ge (al r' a2.1)
    · rw [step_w, step_w, ite_eq_left a1.1, ite_eq_right (by omega)]
      exact fun h => I.fal r' r _ a2 a1.1.ge (al r a1.1) (P.symm _ _ _ _ h)
    · rw [step_w, step_w, ite_eq_left a1.1, ite_eq_left a2.1]
      intro hX
      have hne := P.out _ _ _ _ hX
      rcases lt_or_gt_of_ne (fun h => hne (P.inj h)) with h' | h'
      · exact key r' r a2.1 a1.1 a2.2 h' (P.symm _ _ _ _ hX)
      · exact key r r' a1.1 a2.1 a1.2 h' hX
  · -- alive labels are compatible with the filled ones
    intro r r' t hr hr' ht
    have hr2 := old_of_new hr'
    obtain ⟨hc, hh⟩ := c_of_new ht
    rcases filled r hr with a1 | a1
    · rw [step_w, ite_eq_right (by omega)]
      exact I.fal r r' t a1 hr2 hc
    · rw [step_w, ite_eq_left a1.1]
      exact fun hX => hh _ (I.hb_of hi hr2 hc a1.1 (al r a1.1) (P.symm _ _ _ _ hX))
  · intro r
    rw [step_ρ]; split_ifs
    · exact le_rfl
    · exact I.rT r
  · -- positive density
    by_cases h : P.rej s i x v
    · rw [A_rej hi h]
      rw [P.S.M_congr _ _ (y' := s.w) fun r hr => w_old hr]
      exact I.pos v
    · rw [A_not_rej hi h, P.S.M_congr _ _ fun r hr => w_new hr]
      exact (Sys.pl_ne (hq v)).2
  · rcases I.mode v with h | h
    · exact Or.inl h
    · refine Or.inr fun r hr r' hr' => ?_
      rw [step_ρ, step_ρ, h r hr r' hr', mem_Bl.1 hr, mem_Bl.1 hr']

end Inv
end Proc
end
end Thick
