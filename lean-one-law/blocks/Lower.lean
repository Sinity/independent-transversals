import Upper

/-!
# The law of the result, one round: lower bound (P1 of the paper)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Proc R V L J}

/-- `k ε` is small -/
lemma kε (P : Proc R V L J) : 0 < P.a.k * P.a.ε ∧ 13 * (P.a.k * P.a.ε) ≤ 1 := by
  have h1 := P.a.p1
  have h2 := P.a.pp
  have h3 : (1 : ℝ) ≤ P.a.k := by exact_mod_cast P.a.k1
  exact ⟨mul_pos (by linarith) P.a.ε0, by linarith⟩

lemma gam_nonneg (i n : ℕ) : 0 ≤ P.gam i n := by
  obtain ⟨h1, h2⟩ := kε P
  refine mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ?_ _)
  nlinarith

lemma Qtiny {nJ : ℕ} (C : P.a.Rare nJ) :
    C.Q - 1 ≤ P.a.ε * ((1 / (2 * P.a.D)) ^ P.a.k * P.a.η₂ / (2 * P.a.K)) ∧ C.Q - 1 ≤ P.a.ε := by
  have h := C.tiny
  change C.Q ≤ _ at h
  have hD := P.a.D1
  have hK := P.a.K1
  have h1 : (1 / (2 * P.a.D)) ^ P.a.k * P.a.η₂ / (2 * P.a.K) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have h2 : (1 / (2 * P.a.D)) ^ P.a.k ≤ 1 :=
      pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    have h3 : P.a.η₂ ≤ 1 := P.a.η21.trans P.a.η1
    have := mul_le_mul h2 h3 P.a.η20.le zero_le_one
    linarith
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left h1 P.a.ε0.le
  linarith

lemma num_idle {κ S Q : ℝ} (κ0 : 0 < κ) (κ1 : 13 * κ ≤ 1) (S0 : 0 ≤ S) (S1 : S ≤ 2 * κ)
    (Q1 : 1 ≤ Q) (Q2 : Q - 1 ≤ κ) : (1 - 10 * κ ^ 2) * Real.exp (-S) ≤ 1 - Q * S := by
  have b1 : 10 * κ ^ 2 ≤ 10 / 13 * κ := by nlinarith
  have h1 : Real.exp (-S) ≤ 1 + -S + (-S) ^ 2 := exp_le_quad (by
    rw [abs_neg, abs_of_nonneg S0]; linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - 10 * κ ^ 2)
  refine h2.trans ?_
  have h3 : (Q - 1) * S ≤ κ * (2 * κ) := mul_le_mul Q2 S1 S0 κ0.le
  have h4 : S ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ S0 S1 2
  have h5 : 10 * κ ^ 2 * S ≤ 10 * κ ^ 2 * (2 / 13) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg S)]

lemma num_act {κ ε π₀ π E Q : ℝ} (ε0 : 0 < ε) (hε : ε ≤ κ) (π0 : 0 ≤ π) (h : π₀ ≤ π)
    (hE : 1 - 2 * κ ≤ E) (hQ : Q - 1 ≤ ε * π₀) : π * (1 - 3 * κ) ≤ π * E - (Q - 1) * 1 := by
  have h1 := mul_le_mul_of_nonneg_left hE π0
  have h2 := mul_le_mul_of_nonneg_left h ε0.le
  have h3 := mul_le_mul_of_nonneg_right hε π0
  linarith

lemma num_low {X Z m ε : ℝ} (X0 : 0 ≤ X) (m0 : 0 < m) (Z0 : 0 < Z) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (hZ : Z ≤ (1 + ε) * m) : (1 - ε) * (X / m) ≤ X / Z := by
  rw [mul_div_assoc', div_le_div_iff₀ m0 Z0]
  have h1 : (1 - ε) * Z ≤ (1 - ε) * ((1 + ε) * m) :=
    mul_le_mul_of_nonneg_left hZ (by linarith)
  have h2 : (1 - ε) * ((1 + ε) * m) ≤ m := by nlinarith [mul_nonneg (mul_nonneg ε0 ε0) m0.le]
  have := mul_le_mul_of_nonneg_left (h1.trans h2) X0
  linarith

namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T)
include I hi

/-- sum of the hit probabilities of the labels of `y` in a set of rows -/
lemma hit_sum {v : V} {y : R → L} (hy : ∀ r ∈ P.Bl v \ s.A i, s.c r (y r) ≠ 0) :
    ∑ r ∈ P.Bl v \ s.A i, ∑ u, ∑ y', P.q s i u y' * ind (P.hb s i u y' r (y r))
      ≤ 2 * (P.a.k * P.a.ε) := by
  have h1 : ∀ r ∈ P.Bl v \ s.A i,
      ∑ u, ∑ y', P.q s i u y' * ind (P.hb s i u y' r (y r)) ≤ 2 * P.a.ε := fun r hr => by
    have h2 : i ≤ s.ρ r := by
      by_contra h; exact (mem_sdiff.1 hr).2 (State.mem_A.2 (not_le.1 h))
    exact (I.hits hi h2 (hy r hr)).trans (P.a.hit_bound hi (P.θ0 _ _) (P.θ1 _ _)).1
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 : ((P.Bl v \ s.A i).card : ℝ) ≤ P.a.k := by
    exact_mod_cast (card_le_card sdiff_subset).trans (P.size v)
  have := mul_le_mul_of_nonneg_right h2 (by linarith [P.a.ε0] : 0 ≤ 2 * P.a.ε)
  linarith

/-- probability that a label is hit -/
lemma hit_pr (r : R) (t : L) : (I.sys hi.le).Pr (fun x => ∃ u, P.hb s i u (x u) r t)
    ≤ ∑ u, ∑ y', P.q s i u y' * ind (P.hb s i u y' r t) := by
  refine le_trans (le_of_eq ?_) (((I.sys hi.le).Pr_exists univ fun u x =>
    P.hb s i u (x u) r t).trans (le_of_eq ?_))
  · unfold Sys.Pr; congr 1; funext x; exact ind_congr (by simp)
  · refine sum_congr rfl fun u _ => ?_
    exact (I.sys hi.le).E_row u fun y' => ind (P.hb s i u y' r t)

variable {Λ : (V → R → L) → ℝ} {Λ' : (V → R → L) → (R → L) → ℝ} {Γ : ℝ}

/-- what is known after a round in which the labels of `y` survive -/
lemma lo_new {x : V → R → L} (hr : P.Res (P.step s i x) (i + 1) Γ (Λ' x)) {v : V} {y : R → L}
    (hT : ∀ r ∈ P.Bl v, s.ρ r ≠ P.a.T) (hw : ∀ r ∈ s.A i ∩ P.Bl v, y r = s.w r)
    (hy : ∀ r ∈ P.Bl v \ s.A i, s.c r (y r) ≠ 0)
    (h1 : ∀ r ∈ P.act s i v, x v r = y r)
    (h2 : ∀ r ∈ P.Bl v \ s.A i, ∀ u, ¬ P.hb s i u (x u) r (y r)) :
    P.gam (i + 1) (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card
      * (P.φ v y / P.S.M (s.A i ∩ P.Bl v ∪ P.act s i v) (P.φ v) y
        * ((∏ r ∈ (P.Bl v \ s.A i) \ P.act s i v, P.S.α r (y r) * s.c r (y r))
          / ∏ r ∈ (P.Bl v \ s.A i) \ P.act s i v, P.PN s i r (y r)))
      ≤ ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := by
  have sub : P.act s i v ⊆ P.Bl v \ s.A i := fun r hr =>
    mem_sdiff.2 ⟨act_sub s i v hr, disjoint_left.1 (act_dis s i v) hr⟩
  have nr : ¬ P.rej s i x v := by
    rintro ⟨⟨r, hr, u, _, hu⟩, _⟩
    rw [h1 r hr] at hu
    exact h2 r (sub hr) u hu
  have w1 : ∀ r ∈ s.A i ∩ P.Bl v ∪ P.act s i v, y r = (P.step s i x).w r := fun r hr => by
    rw [w_new hr]
    by_cases h : r ∈ s.A i ∩ P.Bl v
    · rw [piecewise_eq_of_mem _ _ _ h, hw r h]
    · rw [piecewise_eq_of_notMem _ _ _ h, h1 r ((mem_union.1 hr).resolve_left h)]
  have h := hr.lo v y (fun r hr => ?_) (fun r hr => ?_)
  · refine le_trans (le_of_eq ?_) h
    unfold lowv
    rw [n_new hi, ite_eq_right nr, T_new hi (subset_refl _), ite_eq_right nr, A_not_rej hi nr,
      P.S.M_congr _ _ w1, ← prod_div_distrib]
    congr 2
    refine prod_congr rfl fun r hr => ?_
    rw [step_c, ind_true (h2 r (mem_sdiff.1 hr).1), mul_one, mul_div_assoc]
  · rw [step_ρ, mem_Bl.1 hr, ite_eq_right (fun h => nr h.2)]
    exact hT r hr
  · rw [A_not_rej hi nr] at hr
    exact w1 r hr

set_option maxHeartbeats 1000000 in
/-- **One round, lower bound.** -/
lemma lo_step (C : P.a.Rare (Fintype.card J)) (h0 : ∀ x, 0 ≤ Λ x) (hs : ∑ x, Λ x = 1)
    (hΛ : ∀ (A : Finset V) (f : (V → R → L) → ℝ), (∀ x, 0 ≤ f x) → Dep A f →
      ∑ x, Λ x * f x ≤ (1 + 4 * C.m * C.p₀) ^ A.card * (I.sys hi.le).E f)
    (hn : ∀ x y, 0 ≤ Λ' x y)
    (hr : ∀ x, Λ x ≠ 0 → P.Res (P.step s i x) (i + 1) Γ (Λ' x)) (v : V) (y : R → L)
    (hT : ∀ r ∈ P.Bl v, s.ρ r ≠ P.a.T) (hw : ∀ r ∈ s.A i ∩ P.Bl v, y r = s.w r) :
    P.gam i (P.n s i v) * P.lowv s i v y
      ≤ ∑ z, (∑ x, Λ x * Λ' x z) * ind (∀ r ∈ P.Bl v, z r = y r) := by
  rw [mix_sum]
  have rhs0 : ∀ x, 0 ≤ ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := fun x =>
    sum_nonneg fun z _ => mul_nonneg (hn x z) (ind_nonneg _)
  by_cases hl : P.lowv s i v y = 0
  · rw [hl, mul_zero]; exact sum_nonneg fun x _ => mul_nonneg (h0 x) (rhs0 x)
  -- the word is alive
  have hφ : P.φ v y ≠ 0 := fun h => hl (by unfold lowv; rw [h]; simp)
  have hy : ∀ r ∈ P.Bl v \ s.A i, s.c r (y r) ≠ 0 := fun r hr h => hl (by
    unfold lowv; rw [prod_eq_zero hr (by rw [h, mul_zero]), mul_zero])
  obtain ⟨kε0, kε1⟩ := kε P
  have e0 := P.a.ε0
  have k1 : (1 : ℝ) ≤ P.a.k := by exact_mod_cast P.a.k1
  have hεk : P.a.ε ≤ P.a.k * P.a.ε := le_mul_of_one_le_left e0.le k1
  obtain ⟨Q1, Q2⟩ := Qtiny C
  have Q3 := C.Q1
  set N := P.Bl v \ s.A i with hN
  set u := 4 * P.a.k * P.a.ε with hu
  set b := 10 * (P.a.k : ℝ) ^ 2 * P.a.ε ^ 2 with hb
  have b' : b = 10 * (P.a.k * P.a.ε) ^ 2 := by rw [hb]; ring
  have b1 : b ≤ 10 / 13 * (P.a.k * P.a.ε) := by rw [b']; nlinarith
  have b0 : 0 ≤ b := by rw [b']; positivity
  have aN : ∀ r ∈ N, i ≤ s.ρ r := fun r hr => by
    by_contra h; exact (mem_sdiff.1 hr).2 (State.mem_A.2 (not_le.1 h))
  set S₀ := ∑ r ∈ N, ∑ u, ∑ y', P.q s i u y' * ind (P.hb s i u y' r (y r)) with hS
  have S1 : S₀ ≤ 2 * (P.a.k * P.a.ε) := I.hit_sum hi hy
  have S0 : 0 ≤ S₀ := sum_nonneg fun r _ => sum_nonneg fun u _ => I.ph0 hi u r _
  have m0 := I.M0 v
  set m := P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w with hm
  have w0 : ∀ r ∈ N, 0 ≤ P.S.α r (y r) * s.c r (y r) := fun r _ =>
    mul_nonneg (P.S.α0 _ _) (I.c0 _ _)
  have hcard : ∀ {A : Finset V}, A ⊆ P.nb s i v → A.card ≤ C.m := fun {A} hA => by
    have h4 : (P.nb2 s i v).card ≤ C.m := by exact_mod_cast (I.nb2_card hi.le v).trans C.hm
    exact (card_le_card (hA.trans (nb_nb2 v))).trans h4
  have hβ : ∀ r ∈ N, P.β r = v := fun r hr => mem_Bl.1 (mem_sdiff.1 hr).1
  have hnb : ∀ r ∈ N, ∀ {x : V → R → L} {u : V} {t : L}, P.hb s i u (x u) r t → u ∈ P.nb s i v :=
    fun r hr x u t h => mem_nb.2 (Or.inr (hβ r hr ▸ hb_nb h))
  have gT : P.a.T - i = P.a.T - (i + 1) + 1 := by omega
  have g0 : ∀ n, 0 ≤ P.gam (i + 1) n := fun n => gam_nonneg _ _
  rcases (P.act s i v).eq_empty_or_nonempty with hact | hact
  · -- the block does not act
    have e1 : s.A i ∩ P.Bl v ∪ P.act s i v = s.A i ∩ P.Bl v := by rw [hact, union_empty]
    have e2 : N \ P.act s i v = N := by rw [hact, sdiff_empty]
    have e3 : (P.Bl v \ (s.A i ∩ P.Bl v)).card = P.n s i v := by
      unfold n; congr 1; ext r; simp only [mem_sdiff, mem_inter]; tauto
    set Ω := ∏ r ∈ N, P.PN s i r (y r) with hΩ
    have Ω0 : 0 < Ω := prod_pos fun r hr => I.PN_pos hi (aN r hr) (hy r hr)
    have Ω1 : Ω ≤ Real.exp (-S₀) := by
      rw [hS, ← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun r _ => I.PN0 hi _ _) fun r _ => ?_
      rw [← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun u _ => by linarith [I.ph1 hi u r (y r)]) fun u _ => ?_
      linarith [Real.add_one_le_exp (-(∑ y', P.q s i u y' * ind (P.hb s i u y' r (y r))))]
    -- probability that all labels survive
    have hh : ∀ r ∈ N, ∑ x, Λ x * ind (∃ u, P.hb s i u (x u) r (y r))
        ≤ C.Q * ∑ u, ∑ y', P.q s i u y' * ind (P.hb s i u y' r (y r)) := fun r hr => by
      refine (hΛ (P.nb s i v) _ (fun x => ind_nonneg _) (dep_ind fun x x' h =>
        exists_congr fun u => ?_)).trans ?_
      · constructor
        · intro h'; rwa [← h u (hnb r hr h')]
        · intro h'; rwa [h u (hnb r hr h')]
      · exact mul_le_mul (C.pow_le (hcard (subset_refl _))) (I.hit_pr hi r (y r))
          (Sys.Pr_nonneg _ _) (by linarith)
    let F : (V → R → L) → Prop := fun x => ∀ r ∈ N, ∀ u, ¬ P.hb s i u (x u) r (y r)
    have hF : 1 - C.Q * S₀ ≤ ∑ x, Λ x * ind (F x) := by
      have h1 : ∀ x, 1 - ∑ r ∈ N, ind (∃ u, P.hb s i u (x u) r (y r)) ≤ ind (F x) := fun x => by
        by_cases h : F x
        · rw [ind_true h]
          have : 0 ≤ ∑ r ∈ N, ind (∃ u, P.hb s i u (x u) r (y r)) :=
            sum_nonneg fun _ _ => ind_nonneg _
          linarith
        · rw [ind_false h]
          simp only [F] at h
          push Not at h
          obtain ⟨r, hr, u, hu⟩ := h
          have := single_le_sum (f := fun r => ind (∃ u, P.hb s i u (x u) r (y r)))
            (fun _ _ => ind_nonneg _) hr
          rw [ind_true ⟨u, hu⟩] at this
          linarith
      have h2 := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (h1 x) (h0 x)
      have h4 : ∑ x, Λ x * (1 - ∑ r ∈ N, ind (∃ u, P.hb s i u (x u) r (y r)))
          = 1 - ∑ r ∈ N, ∑ x, Λ x * ind (∃ u, P.hb s i u (x u) r (y r)) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hs, mul_sum]
        rw [sum_comm]
      have h3 := sum_le_sum hh
      rw [← mul_sum, ← hS] at h3
      rw [h4] at h2
      linarith
    -- the numbers
    have num : (1 - b) * Ω ≤ 1 - C.Q * S₀ := by
      refine (mul_le_mul_of_nonneg_left Ω1 (by linarith)).trans ?_
      rw [b']
      exact num_idle kε0 kε1 S0 S1 Q3 (Q2.trans hεk)
    have key : ∀ x, Λ x * (ind (F x) * (P.gam (i + 1) (P.n s i v) * (P.lowv s i v y / Ω)))
        ≤ Λ x * ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := fun x => by
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      by_cases hFx : F x
      · rw [ind_true hFx, one_mul]
        have h := I.lo_new hi (hr x hx) hT hw hy (fun r hr => by rw [hact] at hr; simp at hr) hFx
        refine le_trans (le_of_eq ?_) h
        rw [e1, e2, e3, P.S.M_congr _ _ hw]
        unfold lowv; ring
      · rw [ind_false hFx, zero_mul]; exact rhs0 x
    refine le_trans ?_ (sum_le_sum fun x _ => key x)
    have e4 : ∑ x, Λ x * (ind (F x) * (P.gam (i + 1) (P.n s i v) * (P.lowv s i v y / Ω)))
        = (∑ x, Λ x * ind (F x)) * (P.gam (i + 1) (P.n s i v) * (P.lowv s i v y / Ω)) := by
      rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    rw [e4]
    have l0 : 0 ≤ P.lowv s i v y :=
      mul_nonneg (div_nonneg (P.φ0 v y) m0.le) (prod_nonneg w0)
    have e5 : P.gam i (P.n s i v) = (1 - b) * P.gam (i + 1) (P.n s i v) := by
      unfold gam; rw [gT, pow_succ, ← hb]; ring
    calc _ = (1 - b) * Ω * (P.gam (i + 1) (P.n s i v) * (P.lowv s i v y / Ω)) := by
          rw [e5]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (num.trans hF)
          (mul_nonneg (g0 _) (div_nonneg l0 Ω0.le))
  · -- the block acts
    obtain ⟨r₀, hr₀⟩ := hact
    have sub : P.act s i v ⊆ N := fun r hr =>
      mem_sdiff.2 ⟨act_sub s i v hr, disjoint_left.1 (act_dis s i v) hr⟩
    set mI := P.S.M (s.A i ∩ P.Bl v ∪ P.act s i v) (P.φ v) y with hmI
    -- `mI` is not small
    have mI1 : P.a.η₂ ≤ mI := by
      have hp : 0 < mI := by
        have h1 : 0 < P.φ v y := lt_of_le_of_ne (P.φ0 v y) hφ.symm
        have h2 : 0 < P.S.wt y := prod_pos fun r _ => P.αp r _
        refine lt_of_lt_of_le (mul_pos h2 h1) ?_
        rw [hmI]
        unfold Sys.M Sys.E
        have := single_le_sum (f := fun z => P.S.wt z
          * P.φ v ((s.A i ∩ P.Bl v ∪ P.act s i v).piecewise y z))
          (fun z _ => mul_nonneg (P.S.wt0 z) (P.φ0 v _)) (mem_univ y)
        have e : (s.A i ∩ P.Bl v ∪ P.act s i v).piecewise y y = y :=
          funext fun r => by simp [Finset.piecewise]
        rwa [e] at this
      rcases I.mode v with h | h
      · exact P.a.η21.trans ((h _ (union_subset inter_subset_right (act_sub s i v)) y).resolve_left
          hp.ne')
      · have h1 : s.A i ∩ P.Bl v ∪ P.act s i v = P.Bl v := by
          refine subset_antisymm (union_subset inter_subset_right (act_sub s i v)) fun r hr => ?_
          refine mem_union_right _ (mem_act.2 ⟨mem_Bl.1 hr, ?_⟩)
          rw [h r hr r₀ (act_sub s i v hr₀)]; exact (mem_act.1 hr₀).2
        have h2 : mI = P.φ v y := by
          rw [hmI, h1]
          unfold Sys.M
          rw [← P.S.E_const (P.φ v y)]
          congr 1; funext z
          exact P.φd v _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
        rw [h2]; exact (P.φη v y).resolve_left hφ
    have mI0 : 0 < mI := lt_of_lt_of_le P.a.η20 mI1
    obtain ⟨z1, z2, z3⟩ := I.Zb hi.le v
    set Z := P.S.E (P.S.num (s.A i) s.w s.c (P.Bl v) (P.act s i v) (P.φ v)) with hZ
    -- probability of the choice
    set π := ∑ y', P.q s i v y' * ind (∀ r ∈ P.act s i v, y' r = y r) with hπ
    have π1 : π = (∏ r ∈ P.act s i v, P.S.α r (y r) * s.c r (y r)) * mI / Z := by
      rw [hπ]
      have := Sys.pl_pin I.c0 (P.a.err_bounds hi.le).1.le (P.φ0 v) (I.t1 v) (I.tφ v)
        (act_sub s i v) (act_dis s i v) (I.M0 v) (I.dl hi.le v) P.a.ε0.le
        (by linarith [P.a.ε1]) y
      refine this.trans ?_
      congr 2
      refine P.S.M_congr _ _ fun r hr => ?_
      by_cases h : r ∈ s.A i ∩ P.Bl v
      · rw [piecewise_eq_of_mem _ _ _ h, hw r h]
      · rw [piecewise_eq_of_notMem _ _ _ h]
    have mK : m ≤ P.a.K := P.S.E_le_of fun z => P.φK v _
    have hK := P.a.K1
    have hD := P.a.D1
    have Z2 : Z ≤ 2 * P.a.K := by nlinarith [P.a.ε1]
    have π2 : (1 / (2 * P.a.D)) ^ P.a.k * P.a.η₂ / (2 * P.a.K) ≤ π := by
      rw [π1]
      refine div_le_div₀ (mul_nonneg (prod_nonneg fun r hr => w0 r (sub hr)) mI0.le) ?_ z3 Z2
      refine mul_le_mul ?_ mI1 P.a.η20.le (prod_nonneg fun r hr => w0 r (sub hr))
      calc (1 / (2 * P.a.D)) ^ P.a.k ≤ (1 / (2 * P.a.D)) ^ (P.act s i v).card :=
            pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith)
              (act_card s i v)
        _ = ∏ _r ∈ P.act s i v, 1 / (2 * P.a.D) := by rw [prod_const]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun r hr =>
            I.clo r (y r) (mem_act.1 hr).2.ge (hy r (sub hr))
    have π0 : 0 ≤ π := sum_nonneg fun y' _ => mul_nonneg (I.q0 v y') (ind_nonneg _)
    -- the event
    let F1 : (V → R → L) → Prop := fun x => ∀ r ∈ P.act s i v, x v r = y r
    let F2 : (V → R → L) → Prop := fun x => ∀ r ∈ N, ∀ u, ¬ P.hb s i u (x u) r (y r)
    have self : ∀ r ∈ N, ∀ y' t, ¬ P.hb s i v y' r t := by
      rintro r hr y' t ⟨_, _, r', h3, _, h5⟩
      exact P.out _ _ _ _ h5 ((hβ r hr).trans (mem_act.1 h3).1.symm)
    have E2 : 1 - 2 * (P.a.k * P.a.ε) ≤ (I.sys hi.le).E fun x => ind (F2 x) := by
      have h1 : (I.sys hi.le).Pr (fun x => ¬ F2 x) ≤ S₀ := by
        refine ((I.sys hi.le).Pr_mono (B' := fun x => ∃ r ∈ N, ∃ u, P.hb s i u (x u) r (y r))
          fun x h => ?_).trans (((I.sys hi.le).Pr_exists _ _).trans
            (sum_le_sum fun r _ => I.hit_pr hi r (y r)))
        simp only [F2] at h; push Not at h; exact h
      have h2 : (I.sys hi.le).Pr (fun x => ¬ F2 x) = 1 - (I.sys hi.le).E fun x => ind (F2 x) := by
        unfold Sys.Pr
        simp only [ind_not]
        rw [Sys.E_sub, Sys.E_const]
      linarith
    have E3 : (I.sys hi.le).E (fun x => ind (F1 x) * ind (F2 x))
        = π * (I.sys hi.le).E fun x => ind (F2 x) := by
      rw [(I.sys hi.le).E_indep (A := {v}) (B := univ.erase v) (by simp)
        (F := fun x => ind (F1 x)) (G := fun x => ind (F2 x))]
      · congr 1
        exact (I.sys hi.le).E_row v fun y' => ind (∀ r ∈ P.act s i v, y' r = y r)
      · intro x x' h
        beta_reduce
        simp only [F1, h v (mem_singleton_self v)]
      · intro x x' h
        refine ind_congr (forall_congr' fun r => forall_congr' fun hr => forall_congr' fun u => ?_)
        by_cases huv : u = v
        · subst huv
          exact ⟨fun _ => self r hr _ _, fun _ => self r hr _ _⟩
        · rw [h u (mem_erase.2 ⟨huv, mem_univ _⟩)]
    have low := law_lower (S := I.sys hi.le) hs (A := P.nb s i v) (Q := C.Q) (F := 1)
      (f := fun x => ind (F1 x) * ind (F2 x)) (fun f f0 fd => (hΛ _ f f0 fd).trans
        (mul_le_mul_of_nonneg_right (C.pow_le (hcard (subset_refl _))) (Sys.E0 _ f0))) Q3
      (fun x => mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (fun x => mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _)) (fun x x' h => by
        beta_reduce
        congr 1
        · simp only [F1, h v (self_nb v)]
        · refine ind_congr (forall_congr' fun r => forall_congr' fun hr =>
            forall_congr' fun u => not_congr ?_)
          constructor
          · intro h'; rwa [← h u (hnb r hr h')]
          · intro h'; rwa [h u (hnb r hr h')])
    rw [E3] at low
    have hF : π * (1 - 3 * (P.a.k * P.a.ε)) ≤ ∑ x, Λ x * (ind (F1 x) * ind (F2 x)) := by
      exact (num_act e0 hεk π0 π2 E2 Q1).trans low
    -- the value
    set n' := (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card with hn'
    set W := P.φ v y / mI * ∏ r ∈ N \ P.act s i v, P.S.α r (y r) * s.c r (y r) with hW
    have W0 : 0 ≤ W := mul_nonneg (div_nonneg (P.φ0 v y) mI0.le)
      (prod_nonneg fun r hr => w0 r (mem_sdiff.1 hr).1)
    have key : ∀ x, Λ x * (ind (F1 x) * ind (F2 x)) * (P.gam (i + 1) n' * W)
        ≤ Λ x * ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := fun x => by
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul, zero_mul]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      by_cases h1 : F1 x
      · by_cases h2 : F2 x
        · rw [ind_true h1, ind_true h2, one_mul, one_mul]
          refine le_trans ?_ (I.lo_new hi (hr x hx) hT hw hy h1 h2)
          refine mul_le_mul_of_nonneg_left ?_ (g0 _)
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (P.φ0 v y) mI0.le)
          have pp : 0 < ∏ r ∈ N \ P.act s i v, P.PN s i r (y r) := prod_pos fun r hr =>
            I.PN_pos hi (aN r (mem_sdiff.1 hr).1) (hy r (mem_sdiff.1 hr).1)
          rw [le_div_iff₀ pp]
          exact mul_le_of_le_one_right (prod_nonneg fun r hr => w0 r (mem_sdiff.1 hr).1)
            (prod_le_one₀ (fun r _ => I.PN0 hi _ _) fun r _ => I.PN1 hi _ _)
        · rw [ind_false h2, mul_zero, zero_mul]; exact rhs0 x
      · rw [ind_false h1, zero_mul, zero_mul]; exact rhs0 x
    refine le_trans ?_ (sum_le_sum fun x _ => key x)
    rw [← sum_mul]
    -- compare
    have hlt : n' + 1 ≤ P.n s i v := by
      refine card_lt_card ((ssubset_iff_of_subset fun r h => ?_).2 ⟨r₀, sub hr₀, ?_⟩)
      · simp only [mem_sdiff, mem_union, mem_inter] at h ⊢; tauto
      · simp only [mem_sdiff, mem_union, not_and, not_not]
        exact fun _ => Or.inr hr₀
    have g1 : P.gam i (P.n s i v) ≤ (1 - u) * P.gam (i + 1) n' := by
      unfold gam
      rw [← hu, ← hb, gT]
      have u0 : 0 ≤ 1 - u := by rw [hu]; linarith
      have u1 : 1 - u ≤ 1 := by rw [hu]; linarith
      have h1 : (1 - u) ^ P.n s i v ≤ (1 - u) ^ (n' + 1) := pow_le_pow_of_le_one u0 u1 hlt
      have h2 : (1 - b) ^ (P.a.T - (i + 1) + 1) ≤ (1 - b) ^ (P.a.T - (i + 1)) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)
      calc _ ≤ (1 - u) ^ (n' + 1) * (1 - b) ^ (P.a.T - (i + 1)) :=
            mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg u0 _)
        _ = _ := by rw [pow_succ]; ring
    have l1 : (1 - P.a.ε) * P.lowv s i v y ≤ π * W := by
      have e1 : ∏ r ∈ N, P.S.α r (y r) * s.c r (y r)
          = (∏ r ∈ P.act s i v, P.S.α r (y r) * s.c r (y r))
            * ∏ r ∈ N \ P.act s i v, P.S.α r (y r) * s.c r (y r) := by
        rw [mul_comm]; exact (prod_sdiff sub).symm
      have e2 : π * W = P.φ v y * (∏ r ∈ N, P.S.α r (y r) * s.c r (y r)) / Z := by
        rw [π1, hW, e1]; field_simp
      have e3 : P.lowv s i v y = P.φ v y * (∏ r ∈ N, P.S.α r (y r) * s.c r (y r)) / m := by
        unfold lowv; rw [← hm, ← hN]; ring
      rw [e2, e3]
      have X0 : 0 ≤ P.φ v y * ∏ r ∈ N, P.S.α r (y r) * s.c r (y r) :=
        mul_nonneg (P.φ0 v y) (prod_nonneg w0)
      exact num_low X0 m0 z3 e0.le (by linarith [P.a.ε1]) z2
    have l0 : 0 ≤ P.lowv s i v y :=
      mul_nonneg (div_nonneg (P.φ0 v y) m0.le) (prod_nonneg w0)
    have f1 : (1 - u) * P.lowv s i v y ≤ π * (1 - 3 * (P.a.k * P.a.ε)) * W := by
      have h1 : (1 - u) ≤ (1 - 3 * (P.a.k * P.a.ε)) * (1 - P.a.ε) := by rw [hu]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 l0
      have h3 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - 3 * (P.a.k * P.a.ε))
      linarith
    calc _ ≤ (1 - u) * P.gam (i + 1) n' * P.lowv s i v y := mul_le_mul_of_nonneg_right g1 l0
      _ = P.gam (i + 1) n' * ((1 - u) * P.lowv s i v y) := by ring
      _ ≤ P.gam (i + 1) n' * (π * (1 - 3 * (P.a.k * P.a.ε)) * W) :=
          mul_le_mul_of_nonneg_left f1 (g0 _)
      _ = π * (1 - 3 * (P.a.k * P.a.ε)) * (P.gam (i + 1) n' * W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hF (mul_nonneg (g0 _) W0)

end Inv
end Proc
end
end Thick
