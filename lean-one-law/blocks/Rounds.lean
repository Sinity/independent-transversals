import Last

/-!
# All rounds

`res_T` treats the last step, `rounds` is the induction over the rounds: for every state with the
invariants there is a law of the final word with the claimed bounds.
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
variable {s : State R L}

section
variable (I : P.Inv P.a.T s)
include I

lemma fill_T (v : V) : s.A P.a.T ∩ P.Bl v ∪ P.act s P.a.T v = P.Bl v := by
  refine subset_antisymm (union_subset inter_subset_right (act_sub s _ v)) fun r hr => ?_
  rcases lt_or_eq_of_le (I.rT r) with h | h
  · exact mem_union_left _ (mem_inter.2 ⟨State.mem_A.2 h, hr⟩)
  · exact mem_union_right _ (mem_act.2 ⟨mem_Bl.1 hr, h⟩)

lemma rv_eq (v : V) (y : R → L) {r : R} (hr : r ∈ P.Bl v) :
    P.rv s y r = (s.A P.a.T ∩ P.Bl v).piecewise s.w y r := by
  unfold rv
  by_cases h : r ∈ s.A P.a.T ∩ P.Bl v
  · have := State.mem_A.1 (mem_inter.1 h).1
    rw [piecewise_eq_of_mem _ _ _ h, ite_eq_right (by omega)]
  · rw [piecewise_eq_of_notMem _ _ _ h, ite_eq_left]
    have h1 : ¬ s.ρ r < P.a.T := fun h' => h (mem_inter.2 ⟨State.mem_A.2 h', hr⟩)
    have := I.rT r
    omega

omit I [Fintype J] in
lemma M_all {v : V} {F : (R → L) → ℝ} (hF : Dep (P.Bl v) F) (y : R → L) :
    P.S.M (P.Bl v) F y = F y := by
  unfold Sys.M
  rw [← P.S.E_const (F y)]
  congr 1; funext z
  exact hF _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr

/-- the last choice of one block -/
lemma last_mean {v : V} {j : J} {T : Finset R} (hT : T ⊆ P.Bl v) (z : R → L) :
    ∑ y, P.q s P.a.T v y * (ind (∀ r ∈ T, P.rv s y r = z r) * P.h v j (P.rv s y))
      ≤ P.pot s P.a.T (P.kp z) v j T z := by
  have p0 := I.pot0 (kp0 (P := P) z) v j T z
  by_cases hz : Usable (s.A P.a.T) s.w s.c T z
  swap
  · -- impossible word
    refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) p0
    by_cases hy : P.q s P.a.T v y = 0
    · rw [hy, zero_mul]
    rw [ind_false, zero_mul, mul_zero]
    intro h
    refine hz fun r hr => ?_
    have hB := hT hr
    rw [← h r hr]
    constructor
    · intro hA
      have := State.mem_A.1 hA
      unfold rv; rw [ite_eq_right (by omega)]
    · intro hA
      have h1 : r ∈ P.act s P.a.T v := by
        have := I.fill_T v ▸ hB
        exact (mem_union.1 this).resolve_left fun h => hA (mem_inter.1 h).1
      unfold rv; rw [ite_eq_left (mem_act.1 h1).2]
      exact I.q_alive hy h1
  rcases (P.act s P.a.T v).eq_empty_or_nonempty with hact | ⟨r₀, hr₀⟩
  · -- the block is full
    have hB : s.A P.a.T ∩ P.Bl v = P.Bl v := by
      have := I.fill_T v; rwa [hact, union_empty] at this
    have e1 : ∀ y, P.h v j (P.rv s y) = P.h v j s.w := fun y => by
      refine P.hd v j _ _ fun r hr => ?_
      have hr' : r ∈ P.Bl v := hr
      rw [I.rv_eq v y hr', hB, piecewise_eq_of_mem _ _ _ hr']
    have e2 : P.S.rat (s.A P.a.T) s.w (P.Bl v) (P.φ v) (P.h v j) T z = P.h v j s.w := by
      unfold rat
      rw [hB, union_eq_left.2 hT, M_all (P.φd v), M_all]
      · have h1 : P.φ v ((P.Bl v).piecewise s.w z) = P.φ v s.w :=
          P.φd v _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
        have h2 : P.h v j ((P.Bl v).piecewise s.w z) = P.h v j s.w :=
          P.hd v j _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
        rw [h1, h2, mul_div_cancel_left₀]
        have := I.pos v
        rwa [hB, M_all (P.φd v)] at this
      · exact (P.φd v).mul (P.hd v j)
    have e3 : T \ s.A P.a.T = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      exact fun r hr => (mem_inter.1 (hB.symm ▸ hT hr)).1
    unfold pot
    rw [e2, e3, prod_empty, mul_one]
    calc _ ≤ ∑ y, P.q s P.a.T v y * P.h v j s.w := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (I.q0 v y)
          rw [e1]; exact mul_le_of_le_one_left (P.h0 _ _ _) (ind_le_one _)
      _ = P.h v j s.w := by rw [← sum_mul, I.q1 le_rfl, one_mul]
      _ ≤ _ := le_add_of_nonneg_right (P.a.ξ0 _)
  · -- the block acts
    have hr := act_sub s _ v hr₀
    have hρ := (mem_act.1 hr₀).2
    have hη := I.eta hr hρ.ge
    have hlt : 0 < P.n s P.a.T v :=
      card_pos.2 ⟨r₀, mem_sdiff.2 ⟨hr, disjoint_left.1 (act_dis s _ v) hr₀⟩⟩
    have hn : P.n s P.a.T v ≤ P.a.k := (card_le_card sdiff_subset).trans (P.size v)
    have hj : ∑ y, P.S.pl (s.A P.a.T) s.w s.c (P.Bl v) (P.act s P.a.T v) (P.φ v) y * ind False
        ≤ P.a.p := by
      refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) P.a.p0
      rw [ind_false id, mul_zero]
    have H := Sys.pl_step I.c0 (P.a.err_bounds le_rfl).1.le (P.φ0 v) (I.t1 v) (I.tφ v)
      (act_sub s _ v) (act_dis s _ v) (I.M0 v) (I.dl le_rfl v) P.a.ε0.le (by linarith [P.a.ε1])
      (P.h0 v j) (P.hH v j) (P.φK v) P.a.η0 hη P.a.KK P.a.K'1 (I.tst v j) hT
      ((card_le_card hT).trans (P.size v)) hz (fun _ => False) hj
      (κ₁ := fun r => P.kp z (s.ρ r) r) (κ₂ := fun r => P.kp z (s.ρ r) r)
      (fun r => kp0 z _ r) (fun r => kp0 z _ r)
      (fun r hr => by
        have h1 := (mem_act.1 (mem_inter.1 hr).2).2
        beta_reduce; rw [h1]
        refine (I.chi r (z r) h1.ge).trans (le_of_eq ?_)
        unfold kp; rw [min_self])
      (fun r => by beta_reduce; linarith [kp0 (P := P) z (s.ρ r) r])
      (P.a.ξ0 0) (P.a.ξ1 _ hn) (P.a.ξr _ _ hlt)
    refine le_trans (sum_le_sum fun y _ => ?_) H
    by_cases hy : P.S.pl (s.A P.a.T) s.w s.c (P.Bl v) (P.act s P.a.T v) (P.φ v) y = 0
    · unfold q; rw [hy, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (I.q0 v y)
    rw [ite_eq_right id]
    have hM := (Sys.pl_ne hy).2
    rw [I.fill_T v, M_all (P.φd v)] at hM
    have e1 : (T \ s.A P.a.T) \ P.act s P.a.T v = ∅ := by
      ext r
      simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not, and_imp]
      intro h1 h2
      have := I.fill_T v ▸ hT h1
      exact (mem_union.1 this).resolve_left fun h => h2 (mem_inter.1 h).1
    have e2 : P.S.M (s.A P.a.T ∩ P.Bl v ∪ P.act s P.a.T v ∪ T) (fun y => P.φ v y * P.h v j y)
          ((s.A P.a.T ∩ P.Bl v ∪ P.act s P.a.T v).piecewise
            ((s.A P.a.T ∩ P.Bl v).piecewise s.w y) z)
        / P.S.M (s.A P.a.T ∩ P.Bl v ∪ P.act s P.a.T v) (P.φ v)
          ((s.A P.a.T ∩ P.Bl v).piecewise s.w y) = P.h v j (P.rv s y) := by
      rw [I.fill_T v, union_eq_left.2 hT, M_all (P.φd v), M_all ((P.φd v).mul (P.hd v j))]
      have h1 : P.φ v ((P.Bl v).piecewise ((s.A P.a.T ∩ P.Bl v).piecewise s.w y) z)
          = P.φ v ((s.A P.a.T ∩ P.Bl v).piecewise s.w y) :=
        P.φd v _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
      have h2 : P.h v j ((P.Bl v).piecewise ((s.A P.a.T ∩ P.Bl v).piecewise s.w y) z)
          = P.h v j (P.rv s y) := P.hd v j _ _ fun r hr => by
        have hr' : r ∈ P.Bl v := hr
        rw [I.rv_eq v y hr']; exact piecewise_eq_of_mem _ _ _ hr
      rw [h1, h2, mul_div_cancel_left₀ _ hM]
    rw [e1, prod_empty, mul_one, e2]
    have i1 : ind (∀ r ∈ T, P.rv s y r = z r) ≤ ind (∀ r ∈ T ∩ P.act s P.a.T v, y r = z r) :=
      ind_mono fun h r hr => by
        have h1 := mem_inter.1 hr
        have h2 := h r h1.1
        unfold rv at h2
        rwa [ite_eq_left (mem_act.1 h1.2).2] at h2
    exact mul_le_mul i1 (le_add_of_nonneg_right (P.a.ξ0 _)) (P.h0 _ _ _) (ind_nonneg _)

/-- **The last step.** -/
theorem res_T : ∃ Λ, P.Res s P.a.T P.GT Λ := by
  obtain ⟨Λ, h0, h1, h2, h3, h4⟩ := I.last_law
  have hmix : ∀ F : (R → L) → ℝ, ∑ z, (∑ x, Λ x * ind (z = P.res s x)) * F z
      = ∑ x, Λ x * F (P.res s x) := fun F => by
    rw [mix_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (P.res s x)]
    · rw [ind_true rfl, one_mul]
    · intro z _ hz; rw [ind_false hz, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hsup : ∀ z, ∑ x, Λ x * ind (z = P.res s x) ≠ 0 → ∃ x, Λ x ≠ 0 ∧ z = P.res s x :=
    fun z hz => by
      obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      refine ⟨x, left_ne_zero_of_mul hx, ?_⟩
      by_contra h
      exact right_ne_zero_of_mul hx (ind_false h)
  have hres : ∀ x v r, r ∈ P.Bl v → P.res s x r = P.rv s (x v) r := fun x v r hr => by
    unfold res rv; rw [mem_Bl.1 hr]
  refine ⟨fun z => ∑ x, Λ x * ind (z = P.res s x), ⟨fun z => ?_, ?_, fun z hz r hr => ?_,
    fun z hz r hr => ?_, fun z hz => ?_, fun z hz v => ?_, fun B j T z hT => ?_,
    fun v y hv hw => ?_⟩⟩
  · exact sum_nonneg fun x _ => mul_nonneg (h0 x) (ind_nonneg _)
  · have := hmix fun _ => 1
    simpa only [mul_one, h1] using this
  · obtain ⟨x, _, rfl⟩ := hsup z hz
    unfold res; rw [ite_eq_right (by omega)]
  · obtain ⟨x, hx, rfl⟩ := hsup z hz
    have hr' : s.ρ r = P.a.T := le_antisymm (I.rT r) hr
    unfold res; rw [ite_eq_left hr']
    exact I.q_alive (h3 x hx _) (mem_act.2 ⟨rfl, hr'⟩)
  · obtain ⟨x, hx, rfl⟩ := hsup z hz
    exact h2 x hx
  · obtain ⟨x, hx, rfl⟩ := hsup z hz
    have h5 := (Sys.pl_ne (h3 x hx v)).2
    rw [I.fill_T v, M_all (P.φd v)] at h5
    intro h6
    refine h5 (Eq.trans (P.φd v _ _ fun r hr => ?_) h6)
    have hr' : r ∈ P.Bl v := hr
    rw [hres x v r hr', I.rv_eq v (x v) hr']
  · rw [hmix fun y => ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y)]
    let f : V → (V → R → L) → ℝ := fun v x =>
      ind (∀ r ∈ T v, P.rv s (x v) r = z r) * P.h v (j v) (P.rv s (x v))
    have e1 : ∀ x, ∏ v ∈ B, (ind (∀ r ∈ T v, P.res s x r = z r) * P.h v (j v) (P.res s x))
        = ∏ v ∈ B, f v x := fun x => prod_congr rfl fun v _ => by
      congr 1
      · exact ind_congr (forall_congr' fun r => forall_congr' fun hr => by
          rw [hres x v r (hT v hr)])
      · exact P.hd v (j v) _ _ fun r hr => hres x v r hr
    simp only [e1]
    have f0 : ∀ v x, 0 ≤ f v x := fun v x => mul_nonneg (ind_nonneg _) (P.h0 _ _ _)
    have fd : ∀ v, Dep {v} (f v) := fun v x x' h => by
      have := h v (mem_singleton_self v)
      change ind (∀ r ∈ T v, P.rv s (x v) r = z r) * P.h v (j v) (P.rv s (x v)) = _
      rw [this]
    refine (h4 B _ (fun x => prod_nonneg fun v _ => f0 v x) (Dep.prod B fun v hv =>
      (fd v).mono (singleton_subset_iff.2 hv))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
    refine (I.sys le_rfl).E_seq P.rk P.inj f0 (fun v => (fd v).mono (singleton_subset_iff.2
      (mem_filter.2 ⟨mem_univ _, le_rfl⟩))) (fun v x => ?_) B (wnn P)
    refine le_trans (le_of_eq ?_) (I.last_mean (hT v) z)
    refine sum_congr rfl fun y _ => ?_
    change P.q s P.a.T v y * f v (update x v y) = _
    simp only [f, update_self]
  · -- a block without left over rows
    rw [hmix fun x => ind (∀ r ∈ P.Bl v, x r = y r)]
    have hB : s.A P.a.T ∩ P.Bl v = P.Bl v := by
      ext r
      rw [mem_inter, State.mem_A]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_ne (I.rT r) (hv r h), h⟩⟩
    rw [hB] at hw
    have e1 : P.Bl v \ s.A P.a.T = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      exact fun r hr => (mem_inter.1 (hB.symm ▸ hr)).1
    have e2 : P.φ v y = P.φ v s.w := P.φd v _ _ hw
    have e3 := I.pos v
    rw [hB, M_all (P.φd v)] at e3
    have e4 : ∀ x, ind (∀ r ∈ P.Bl v, P.res s x r = y r) = 1 := fun x => ind_true fun r hr => by
      rw [hw r hr]
      unfold res; rw [ite_eq_right (hv r hr)]
    simp only [e4, mul_one, h1]
    unfold gam lowv n
    rw [e1, hB, M_all (P.φd v), e2, div_self e3]
    simp

end

/-- **One round.** -/
theorem res_step {i : ℕ} (I : P.Inv i s) (hi : i < P.a.T) (C : P.a.Rare (Fintype.card J)) {Γ : ℝ}
    (Γ0 : 0 ≤ Γ) (H : ∀ s', P.Inv (i + 1) s' → ∃ Λ, P.Res s' (i + 1) Γ Λ) :
    ∃ Λ, P.Res s i (C.Q * Γ) Λ := by
  obtain ⟨Λ, h0, h1, h2, h3, h4⟩ := I.round_law hi C
  have hc : ∀ x, ∃ Λ' : (R → L) → ℝ, (∀ y, 0 ≤ Λ' y) ∧
      (Λ x ≠ 0 → P.Res (P.step s i x) (i + 1) Γ Λ') := fun x => by
    by_cases hx : Λ x = 0
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => absurd hx h⟩
    · obtain ⟨Λ', h'⟩ := H _ (h2 x hx)
      exact ⟨Λ', h'.nn, fun _ => h'⟩
  choose Λ' hn hr using hc
  have hsup : ∀ z, ∑ x, Λ x * Λ' x z ≠ 0 → ∃ x, Λ x ≠ 0 ∧ Λ' x z ≠ 0 := fun z hz => by
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
  refine ⟨fun z => ∑ x, Λ x * Λ' x z, ⟨fun z => ?_, ?_, fun z hz r hρ => ?_,
    fun z hz r hρ => ?_, fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩⟩
  · exact sum_nonneg fun x _ => mul_nonneg (h0 x) (hn x z)
  · have := mix_sum Λ Λ' fun _ => 1
    simp only [mul_one] at this
    rw [this, ← h1]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Λ x = 0
    · rw [hx, zero_mul]
    · rw [(hr x hx).one, mul_one]
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    have hA : r ∈ (P.step s i x).A (i + 1) := (mem_A' hi).2 (Or.inl hρ)
    rw [(hr x hx).fil z hz' r (State.mem_A.1 hA), step_w, ite_eq_right (by omega)]
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    by_cases hA : r ∈ (P.step s i x).A (i + 1)
    · rcases (mem_A' hi).1 hA with h | h
      · omega
      · rw [(hr x hx).fil z hz' r (State.mem_A.1 hA), step_w, ite_eq_left h.1]
        exact I.q_alive (h3 x hx _) (mem_act.2 ⟨rfl, h.1⟩)
    · refine (c_of_new ((hr x hx).alv z hz' r ?_)).1
      by_contra h; exact hA (State.mem_A.2 (not_le.1 h))
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).ok z hz'
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).den z hz'
  · exact fun B j T z hT => I.up_step hi C Γ0 h0 h3 h4 hr B j T z hT
  · exact fun v y hT hw => I.lo_step hi C h0 h1 h4 hn hr v y hT hw

/-- **All rounds.** -/
theorem rounds (C : P.a.Rare (Fintype.card J)) (m : ℕ) : ∀ i, i + m = P.a.T → ∀ s, P.Inv i s →
    ∃ Λ, P.Res s i (C.Q ^ m * P.GT) Λ := by
  induction m with
  | zero =>
    intro i hi s I
    have : i = P.a.T := by omega
    subst this
    rw [pow_zero, one_mul]
    exact I.res_T
  | succ m ih =>
    intro i hi s I
    have h := I.res_step (by omega) C (Γ := C.Q ^ m * P.GT)
      (mul_nonneg (pow_nonneg (by linarith [C.Q1]) _) (Real.exp_pos _).le)
      fun s' I' => ih (i + 1) (by omega) s' I'
    rwa [← mul_assoc, ← pow_succ'] at h

end Inv
end Proc
end
end Thick
