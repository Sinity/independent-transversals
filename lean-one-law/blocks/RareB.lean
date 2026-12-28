import Rare

/-!
# The test sums concentrate, and the union of the bad events of one block is rare
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Proc R V L J}

lemma tf0 (v : V) (j : Option J) (y : R → L) : 0 ≤ P.tf v j y := by
  cases j with
  | none => exact zero_le_one
  | some j => exact mul_nonneg (P.φ0 v y) (P.h0 v j y)

lemma tf_le (v : V) (j : Option J) (y : R → L) : P.tf v j y ≤ P.a.K * P.a.H := by
  have k := P.a.K1
  have h := P.a.H1
  cases j with
  | none => exact (one_le_mul_of_one_le_of_one_le k h : (1 : ℝ) ≤ _)
  | some j => exact mul_le_mul (P.φK v y) (P.hH v j y) (P.h0 v j y) (by linarith)

/-- one bad event for each block -/
def bad (P : Proc R V L J) (s : State R L) (i : ℕ) (v : V) (x : V → R → L) : Prop :=
  P.E1 s i v x ∨ P.E2 s i v x ∨ P.E3 s i v x

lemma TS_congr {c : R → L → ℝ} {r : R} {C : Finset R} {μ : (R → L) → ℝ} {z z' : R → L}
    (h : ∀ r' ∈ C, z r' = z' r') : P.TS c r C μ z = P.TS c r C μ z' := by
  unfold TS
  refine sum_congr rfl fun t _ => ?_
  rw [P.S.M_congr _ _ fun r' hr' => ?_]
  by_cases h' : r' = r
  · rw [h', update_self, update_self]
  · rw [update_of_ne h', update_of_ne h', h r' ((mem_insert.1 hr').resolve_left h')]

namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T)
include I hi

/-- one test sum -/
lemma E1_pr {nJ : ℕ} (C : P.a.Rare nJ) {v : V} {r : R} (hv : r ∈ P.Bl v) (hr : i ≤ s.ρ r)
    (B : Finset R) (z : R → L) (j : Option J) :
    (I.sys hi.le).Pr (fun x => P.a.lam * P.a.ε < |P.TS (P.step s i x).c r B (P.tf v j) z
      - P.TS s.c r B (P.tf v j) z|) ≤ 2 * Real.exp (C.τ₁ ^ 2 * (2 * (P.a.K * P.a.H) / P.a.D
        * (P.a.k * P.a.l)) * (P.a.K * P.a.H) - C.τ₁ * (P.a.lam * P.a.ε)) := by
  have hrA : r ∉ s.A i := fun h => by have := State.mem_A.1 h; omega
  have K0 : 0 < P.a.K * P.a.H := mul_pos (by linarith [P.a.K1]) (by linarith [P.a.H1])
  have l0 := P.a.l0
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have e0 := P.a.ε0
  have e1 := P.a.ε1
  let μ : L → ℝ := fun t => P.S.M (insert r B) (P.tf v j) (update z r t)
  have μ0 : ∀ t, 0 ≤ μ t := fun t => P.S.M_nonneg (tf0 v j) _ _
  have μ1 : ∀ t, μ t ≤ P.a.K * P.a.H := fun t => P.S.E_le_of fun y => tf_le v j _
  let g : L → ℝ := fun t => P.S.α r t * s.c r t * μ t / P.PN s i r t
  have g0 : ∀ t, 0 ≤ g t := fun t =>
    div_nonneg (mul_nonneg (mul_nonneg (P.S.α0 r t) (I.c0 r t)) (μ0 t)) (I.PN0 hi r t)
  have gz : ∀ t, s.c r t = 0 → g t = 0 := fun t ht => by simp [g, ht]
  -- `g` is small
  have g1 : ∀ t, g t ≤ 101 / 100 * (P.S.α r t * s.c r t * (P.a.K * P.a.H)) := fun t => by
    have a0 := mul_nonneg (P.S.α0 r t) (I.c0 r t)
    by_cases ht : s.c r t = 0
    · rw [gz t ht, ht]; simp
    · have hP := (I.PN_ge hi hr ht).1
      rw [div_le_iff₀ (I.PN_pos hi hr ht)]
      have h1 := mul_le_mul_of_nonneg_left (μ1 t) a0
      have h2 : (1 : ℝ) ≤ 101 / 100 * P.PN s i r t := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg a0 K0.le)
      linarith
  have g2 : ∀ t, g t ≤ 2 * (P.a.K * P.a.H) / P.a.D := fun t => by
    refine (g1 t).trans ?_
    have h1 := (I.chi r t hr).trans (P.a.kap_le hi.le (P.θ0 r t) (P.θ1 r t))
    have h2 := mul_le_mul_of_nonneg_right h1 K0.le
    have h3 : 3 / (2 * P.a.D) * (P.a.K * P.a.H) = 3 / 4 * (2 * (P.a.K * P.a.H) / P.a.D) := by
      field_simp; ring
    have h4 : 0 ≤ 2 * (P.a.K * P.a.H) / P.a.D := by positivity
    linarith
  have hit := I.t1 v |>.row hv hrA
  have g3 : ∑ t, g t ≤ 2 * (P.a.K * P.a.H) := by
    refine (sum_le_sum fun t _ => g1 t).trans ?_
    rw [← mul_sum, ← sum_mul]
    have h1 := (abs_le.1 hit).2
    have h2 := (P.a.err_bounds hi.le).2
    have h3 := P.a.lam_le'
    have h4 : ∑ t, P.S.α r t * s.c r t ≤ 101 / 100 := by linarith
    have := mul_le_mul_of_nonneg_right h4 K0.le
    linarith
  let hh : V → (R → L) → L → Prop := fun u y t => P.hb s i u y r t
  have ph : ∀ t, s.c r t ≠ 0 → ∑ u, (I.sys hi.le).ph hh u t ≤ 2 * P.a.ε := fun t ht =>
    (I.hits hi hr ht).trans (P.a.hit_bound hi (P.θ0 r t) (P.θ1 r t)).1
  have H := (I.sys hi.le).conc hh g0 (s := 2 * (P.a.K * P.a.H) / P.a.D * (P.a.k * P.a.l))
    (t := C.τ₁) (V := P.a.K * P.a.H) (u := P.a.lam * P.a.ε) (by positivity) C.h1 (fun u y => ?_)
    C.s1 ?_
  · refine le_trans (le_of_eq ?_) H
    congr 1; funext x
    have e1 : P.TS (P.step s i x).c r B (P.tf v j) z = ∑ t, g t * nh hh x t := by
      refine sum_congr rfl fun t _ => ?_
      rw [nh_eq, step_c]; simp only [g, μ]; ring
    have e2 : P.TS s.c r B (P.tf v j) z = ∑ t, g t * (I.sys hi.le).pn hh t := by
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : s.c r t = 0
      · rw [gz t ht, ht]; simp
      · have hp : (I.sys hi.le).pn hh t = P.PN s i r t := rfl
        rw [hp]
        simp only [g, μ]
        rw [div_mul_cancel₀ _ (I.PN_pos hi hr ht).ne']
    rw [e1, e2]
  · -- one block hits few labels
    calc ∑ t, g t * ind (hh u y t)
        ≤ ∑ t, 2 * (P.a.K * P.a.H) / P.a.D * ∑ r' ∈ P.act s i u,
            ind (s.c r' (y r') ≠ 0) * ind (s.c r t ≠ 0 ∧ P.X r' (y r') r t) := by
          refine sum_le_sum fun t _ => mul_le_mul (g2 t) ?_ (ind_nonneg _) (by positivity)
          by_cases h : hh u y t
          · obtain ⟨_, h2, r', h3, h4, h5⟩ := h
            refine (ind_le_one _).trans ?_
            have h6 : ind (s.c r' (y r') ≠ 0) * ind (s.c r t ≠ 0 ∧ P.X r' (y r') r t) = 1 := by
              rw [ind_true h4, ind_true ⟨h2, P.symm _ _ _ _ h5⟩, one_mul]
            rw [← h6]
            exact single_le_sum (f := fun r' => ind (s.c r' (y r') ≠ 0)
              * ind (s.c r t ≠ 0 ∧ P.X r' (y r') r t))
              (fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) h3
          · rw [ind_false h]
            exact sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
      _ = 2 * (P.a.K * P.a.H) / P.a.D * ∑ r' ∈ P.act s i u, ind (s.c r' (y r') ≠ 0)
            * ∑ t, ind (s.c r t ≠ 0 ∧ P.X r' (y r') r t) := by
          rw [← mul_sum, sum_comm]; simp only [mul_sum]
      _ ≤ 2 * (P.a.K * P.a.H) / P.a.D * ∑ r' ∈ P.act s i u, P.a.l := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r' hr' => ?_) (by positivity)
          by_cases h : s.c r' (y r') ≠ 0
          · rw [ind_true h, one_mul]
            exact I.deg r' (y r') r (mem_act.1 hr').2.ge h hr
          · rw [ind_false h, zero_mul]; exact l0
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have : ((P.act s i u).card : ℝ) ≤ P.a.k := by exact_mod_cast act_card s i u
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this l0) (by positivity)
  · -- total
    rw [sum_comm]
    have h1 : ∀ t, ∑ u, g t * (I.sys hi.le).ph hh u t ≤ g t * (2 * P.a.ε) := fun t => by
      rw [← mul_sum]
      by_cases ht : s.c r t = 0
      · rw [gz t ht]; simp
      · exact mul_le_mul_of_nonneg_left (ph t ht) (g0 t)
    refine (sum_le_sum fun t _ => h1 t).trans ?_
    rw [← sum_mul]
    have := mul_le_mul_of_nonneg_right g3 (by linarith : 0 ≤ 2 * P.a.ε)
    nlinarith

/-- **The bad event of a block is rare.** -/
theorem bad_pr (C : P.a.Rare (Fintype.card J)) (v : V) :
    (I.sys hi.le).Pr (P.bad s i v) ≤ C.p₀ := by
  have hD : 1 ≤ 4 * P.a.D := by linarith [P.a.D1]
  have hD0 : 0 ≤ P.a.D := by linarith [P.a.D1]
  have hc : ((P.Bl v).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size v
  have k0 : (0 : ℝ) ≤ P.a.k := Nat.cast_nonneg _
  set Q := I.sys hi.le
  -- a finite set of words
  let lst : R → Finset L := fun r =>
    if r ∈ s.A i then {s.w r} else univ.filter fun t => s.c r t ≠ 0
  have lst1 : ∀ r, ((lst r).card : ℝ) ≤ 4 * P.a.D := fun r => by
    by_cases h : r ∈ s.A i
    · simp only [lst, h, ite_true, card_singleton, Nat.cast_one]; exact hD
    · simp only [lst, h, ite_false]
      refine I.alive_card hi.le ?_
      by_contra h'; exact h (State.mem_A.2 (not_le.1 h'))
  let Z : Finset R → Finset (R → L) := fun B =>
    Fintype.piFinset fun r => if r ∈ B then lst r else {s.w r}
  have Z1 : ∀ B ⊆ P.Bl v, ((Z B).card : ℝ) ≤ (4 * P.a.D) ^ P.a.k := fun B hB => by
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ r, (((if r ∈ B then lst r else {s.w r} : Finset L)).card : ℝ)
        = ∏ r ∈ B, ((lst r).card : ℝ) := by
          rw [← prod_subset (subset_univ B) fun r _ hr => by simp [hr]]
          exact prod_congr rfl fun r hr => by simp [hr]
      _ ≤ ∏ _r ∈ B, 4 * P.a.D := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun r _ => lst1 r
      _ = (4 * P.a.D) ^ B.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hD ((card_le_card hB).trans (P.size v))
  have Z2 : ∀ B z, Usable (s.A i) s.w s.c B z → B.piecewise z s.w ∈ Z B := fun B z hz => by
    rw [Fintype.mem_piFinset]
    intro r
    by_cases h : r ∈ B
    · rw [ite_eq_left h, piecewise_eq_of_mem _ _ _ h]
      by_cases h' : r ∈ s.A i
      · simp only [lst, h', ite_true, mem_singleton]; exact (hz r h).1 h'
      · simp only [lst, h', ite_false, mem_filter, mem_univ, true_and]; exact (hz r h).2 h'
    · rw [ite_eq_right h, piecewise_eq_of_notMem _ _ _ h]; exact mem_singleton_self _
  let Bi : Finset R := (P.Bl v).filter fun r => i ≤ s.ρ r
  have Bi1 : (Bi.card : ℝ) ≤ P.a.k :=
    le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hc
  -- first event
  have e1 : Q.Pr (P.E1 s i v) ≤ C.p₀ / 3 := by
    refine le_trans (Q.Pr_mono (B' := fun x => ∃ r ∈ Bi, ∃ B ∈ (P.Bl v).powerset, ∃ z ∈ Z B,
      ∃ j ∈ (univ : Finset (Option J)), P.a.lam * P.a.ε
        < |P.TS (P.step s i x).c r B (P.tf v j) z - P.TS s.c r B (P.tf v j) z|) ?_) ?_
    · rintro x ⟨r, h1, h2, B, h3, h4, z, h5, j, h6⟩
      refine ⟨r, mem_filter.2 ⟨h1, h2⟩, B, mem_powerset.2 h3, _, Z2 B z h5, j, mem_univ _, ?_⟩
      have h7 : ∀ r' ∈ B, B.piecewise z s.w r' = z r' := fun r' hr' =>
        piecewise_eq_of_mem _ _ _ hr'
      rwa [TS_congr h7, TS_congr h7]
    · refine le_trans ?_ C.b1
      set X := 2 * Real.exp (C.τ₁ ^ 2 * (2 * (P.a.K * P.a.H) / P.a.D
        * (P.a.k * P.a.l)) * (P.a.K * P.a.H) - C.τ₁ * (P.a.lam * P.a.ε)) with hX
      have X0 : 0 ≤ X := by positivity
      refine (Q.Pr_exists_le _ _ (c := 2 ^ P.a.k * ((4 * P.a.D) ^ P.a.k
        * ((Fintype.card J + 1) * X))) fun r hr => ?_).trans
        (mul_le_mul_of_nonneg_right Bi1 (by positivity))
      have hr' := mem_filter.1 hr
      refine (Q.Pr_exists_le _ _ (c := (4 * P.a.D) ^ P.a.k * ((Fintype.card J + 1) * X))
        fun B hB => ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · refine (Q.Pr_exists_le _ _ (c := (Fintype.card J + 1) * X) fun z _ => ?_).trans
          (mul_le_mul_of_nonneg_right (Z1 B (mem_powerset.1 hB)) (by positivity))
        refine (Q.Pr_exists_le _ _ (c := X) fun j _ => I.E1_pr hi C hr'.1 hr'.2 B z j).trans
          (le_of_eq ?_)
        rw [card_univ, Fintype.card_option]; push_cast; ring
      · rw [card_powerset]; push_cast
        exact pow_le_pow_right₀ one_le_two (P.size v)
  -- second event
  have e2 : Q.Pr (P.E2 s i v) ≤ C.p₀ / 3 := by
    refine le_trans (Q.Pr_mono (B' := fun x => ∃ r ∈ Bi, ∃ t ∈ univ.filter (fun t => s.c r t ≠ 0),
      ∃ j ∈ Ioo i P.a.T, P.QQ s i j r t + P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D < P.QN s i x j r t)
        ?_) ?_
    · rintro x ⟨r, h1, h2, t, h3, j, h4, h5⟩
      exact ⟨r, mem_filter.2 ⟨h1, h2⟩, t, mem_filter.2 ⟨mem_univ _, h3⟩, j, h4, h5⟩
    · refine le_trans ?_ C.b2
      set X := Real.exp (C.τ₂ ^ 2 * (P.a.k * P.a.l * (P.a.K' + 1))
        * (2 * (P.a.ε * P.a.D)) - C.τ₂ * (P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D)) with hX
      have X0 : 0 ≤ X := by positivity
      refine (Q.Pr_exists_le _ _ (c := 4 * P.a.D * (P.a.T * X)) fun r hr => ?_).trans
        (mul_le_mul_of_nonneg_right Bi1 (by positivity))
      have hr' := mem_filter.1 hr
      refine (Q.Pr_exists_le _ _ (c := P.a.T * X) fun t ht => ?_).trans
        (mul_le_mul_of_nonneg_right (I.alive_card hi.le hr'.2) (by positivity))
      refine (Q.Pr_exists_le _ _ (c := X) fun j hj => I.E2_pr hi C hr'.2 (mem_filter.1 ht).2
        (mem_Ioo.1 hj).1 (mem_Ioo.1 hj).2).trans (mul_le_mul_of_nonneg_right ?_ X0)
      rw [Nat.card_Ioo]
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  -- third event
  have e3 : Q.Pr (P.E3 s i v) ≤ C.p₀ / 3 := by
    refine le_trans (Q.Pr_mono (B' := fun x => ∃ r ∈ Bi, ∃ t ∈ univ.filter (fun t => s.c r t ≠ 0),
      P.OO s i r t + P.a.ε * (P.a.p * P.a.D) < P.ON s i x r t) ?_) ?_
    · rintro x ⟨r, h1, h2, t, h3, h5⟩
      exact ⟨r, mem_filter.2 ⟨h1, h2⟩, t, mem_filter.2 ⟨mem_univ _, h3⟩, h5⟩
    · refine le_trans ?_ C.b3
      refine (Q.Pr_exists_le _ _ fun r hr => ?_).trans
        (mul_le_mul_of_nonneg_right Bi1 (by positivity))
      have hr' := mem_filter.1 hr
      exact (Q.Pr_exists_le _ _ fun t ht => I.E3_pr hi C hr'.2 (mem_filter.1 ht).2).trans
        (mul_le_mul_of_nonneg_right (I.alive_card hi.le hr'.2) (Real.exp_pos _).le)
  have h1 := Q.Pr_or (P.E1 s i v) fun x => P.E2 s i v x ∨ P.E3 s i v x
  have h2 := Q.Pr_or (P.E2 s i v) (P.E3 s i v)
  change Q.Pr (fun x => P.E1 s i v x ∨ P.E2 s i v x ∨ P.E3 s i v x) ≤ _
  linarith

/-- **The law of one round.** No bad event occurs, and the means of functions of few choices grow
at most by a factor close to 1. -/
theorem round_law (C : P.a.Rare (Fintype.card J)) : ∃ Λ : (V → R → L) → ℝ, (∀ x, 0 ≤ Λ x) ∧
    ∑ x, Λ x = 1 ∧ (∀ x, Λ x ≠ 0 → P.Inv (i + 1) (P.step s i x)) ∧
    (∀ x, Λ x ≠ 0 → ∀ v, P.q s i v (x v) ≠ 0) ∧
    ∀ (A : Finset V) (f : (V → R → L) → ℝ), (∀ x, 0 ≤ f x) → Dep A f →
      ∑ x, Λ x * f x ≤ (1 + 4 * C.m * C.p₀) ^ A.card * (I.sys hi.le).E f := by
  have p0 : 0 ≤ C.p₀ := by
    have h := C.b3
    have hD0 : 0 ≤ P.a.D := by linarith [P.a.D1]
    have : 0 ≤ P.a.k * (4 * P.a.D * Real.exp (C.τ₃ ^ 2 * (P.a.k * P.a.l) * (3 * (P.a.p * P.a.D))
      - C.τ₃ * (P.a.ε * (P.a.p * P.a.D)))) := by positivity
    linarith
  obtain ⟨Λ, h0, h1, h2, h3⟩ := (I.sys hi.le).rare_law (P.bad s i) (P.nb2 s i) C.m1
    (fun u v h => nb2_symm u v h) (fun v => by exact_mod_cast (I.nb2_card hi.le v).trans C.hm)
    (fun v => dep_ind fun x x' h => by
      unfold bad
      rw [E1_dep v fun u hu => h u (nb_nb2 v hu), E2_dep hi v h, E3_dep hi v h])
    p0 (I.bad_pr hi C) C.small
  refine ⟨Λ, h0, h1, fun x hx => ?_, fun x hx => (h2 x hx).2, h3⟩
  obtain ⟨h4, h5⟩ := h2 x hx
  exact I.next hi h5 (fun v h => h4 v (Or.inl h)) (fun v h => h4 v (Or.inr (Or.inl h)))
    fun v h => h4 v (Or.inr (Or.inr h))

end Inv
end Proc
end
end Thick
