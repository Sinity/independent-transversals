import RareB

/-!
# The law of the result, one round: upper bounds

`Res` says what is claimed for the law of the final word, given a state before round `i`.
`up_step`: the pointwise bound and the means before (33) and (34) of the paper, one round.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section

namespace Cst.Rare
variable {a : Cst} {nJ : ℕ} (C : a.Rare nJ)

/-- loss factor of one round for one block -/
def Q : ℝ := (1 + 4 * C.m * C.p₀) ^ C.m

lemma p00 : 0 ≤ C.p₀ := by
  have h := C.b3
  have hD0 : 0 ≤ a.D := by linarith [a.D1]
  have : 0 ≤ a.k * (4 * a.D * Real.exp (C.τ₃ ^ 2 * (a.k * a.l) * (3 * (a.p * a.D))
    - C.τ₃ * (a.ε * (a.p * a.D)))) := by positivity
  linarith

lemma one_le : 1 ≤ 1 + 4 * C.m * C.p₀ := by
  have := C.p00
  have : 0 ≤ 4 * (C.m : ℝ) * C.p₀ := by positivity
  linarith

lemma Q1 : 1 ≤ C.Q := one_le_pow₀ C.one_le

lemma pow_le {n : ℕ} (h : n ≤ C.m) : (1 + 4 * C.m * C.p₀) ^ n ≤ C.Q := pow_le_pow_right₀ C.one_le h

end Cst.Rare

namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Proc R V L J)

/-- the bounds for the weights of the labels of `z` in the rounds -/
def kp (z : R → L) (m : ℕ) (r : R) : ℝ := P.a.kap (min m P.a.T) (P.θ r (z r))

/-- lower potential -/
def lowv (s : State R L) (i : ℕ) (v : V) (y : R → L) : ℝ :=
  P.φ v y / P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w * ∏ r ∈ P.Bl v \ s.A i, P.S.α r (y r) * s.c r (y r)

/-- loss factor of the lower bound -/
def gam (i n : ℕ) : ℝ :=
  (1 - 4 * P.a.k * P.a.ε) ^ n * (1 - 10 * P.a.k ^ 2 * P.a.ε ^ 2) ^ (P.a.T - i)

/-- what the law `Λ` of the final word satisfies, given the state `s` before round `i` -/
structure Res (s : State R L) (i : ℕ) (Γ : ℝ) (Λ : (R → L) → ℝ) : Prop where
  nn : ∀ z, 0 ≤ Λ z
  one : ∑ z, Λ z = 1
  fil : ∀ z, Λ z ≠ 0 → ∀ r, s.ρ r < i → z r = s.w r
  alv : ∀ z, Λ z ≠ 0 → ∀ r, i ≤ s.ρ r → s.c r (z r) ≠ 0
  ok : ∀ z, Λ z ≠ 0 → ∀ r r', ¬ P.X r (z r) r' (z r')
  den : ∀ z, Λ z ≠ 0 → ∀ v, P.φ v z ≠ 0
  up : ∀ (B : Finset V) (j : V → J) (T : V → Finset R) (z : R → L), (∀ v, T v ⊆ P.Bl v) →
    ∑ x, Λ x * ∏ v ∈ B, (ind (∀ r ∈ T v, x r = z r) * P.h v (j v) x)
      ≤ Γ ^ B.card * ∏ v ∈ B, P.pot s i (P.kp z) v (j v) (T v) z
  lo : ∀ v y, (∀ r ∈ P.Bl v, s.ρ r ≠ P.a.T) → (∀ r ∈ s.A i ∩ P.Bl v, y r = s.w r) →
    P.gam i (P.n s i v) * P.lowv s i v y ≤ ∑ x, Λ x * ind (∀ r ∈ P.Bl v, x r = y r)

variable {P}

lemma kp0 (z : R → L) (m : ℕ) (r : R) : 0 ≤ P.kp z m r := P.a.kap_nonneg (min_le_right _ _) _

lemma kp3 (z : R → L) (m : ℕ) (r : R) : P.kp z P.a.T r ≤ 3 * P.kp z m r :=
  P.a.kap_T (min_le_right _ _) (min_le_right _ _) (P.θ0 _ _) (P.θ1 _ _)

omit [Fintype V] [Fintype J] in
lemma wnn (P : Proc R V L J) : Nonempty (V → R → L) := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨v, hv⟩ : ∃ v : V, IsEmpty (R → L) := by
    by_contra h'; push Not at h'
    exact h.elim fun v => Classical.choice (h' v)
  have := P.φ1 v
  simp [Sys.E] at this

/-- mixtures -/
lemma mix_sum {X Z : Type*} [Fintype X] [Fintype Z] (Λ : X → ℝ) (Λ' : X → Z → ℝ) (F : Z → ℝ) :
    ∑ z, (∑ x, Λ x * Λ' x z) * F z = ∑ x, Λ x * ∑ z, Λ' x z * F z := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T)
include I hi

/-- **One round, upper bound.** -/
lemma up_step (C : P.a.Rare (Fintype.card J)) {Γ : ℝ} (Γ0 : 0 ≤ Γ) {Λ : (V → R → L) → ℝ}
    (h0 : ∀ x, 0 ≤ Λ x) (hq : ∀ x, Λ x ≠ 0 → ∀ v, P.q s i v (x v) ≠ 0)
    (hΛ : ∀ (A : Finset V) (f : (V → R → L) → ℝ), (∀ x, 0 ≤ f x) → Dep A f →
      ∑ x, Λ x * f x ≤ (1 + 4 * C.m * C.p₀) ^ A.card * (I.sys hi.le).E f)
    {Λ' : (V → R → L) → (R → L) → ℝ}
    (hr : ∀ x, Λ x ≠ 0 → P.Res (P.step s i x) (i + 1) Γ (Λ' x))
    (B : Finset V) (j : V → J) (T : V → Finset R) (z : R → L) (hT : ∀ v, T v ⊆ P.Bl v) :
    ∑ y, (∑ x, Λ x * Λ' x y) * ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y)
      ≤ (C.Q * Γ) ^ B.card * ∏ v ∈ B, P.pot s i (P.kp z) v (j v) (T v) z := by
  have hF : ∀ y, 0 ≤ ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y) := fun y =>
    prod_nonneg fun v _ => mul_nonneg (ind_nonneg _) (P.h0 _ _ _)
  have p0 : 0 ≤ ∏ v ∈ B, P.pot s i (P.kp z) v (j v) (T v) z :=
    prod_nonneg fun v _ => I.pot0 (kp0 z) _ _ _ _
  have Q0 : 0 ≤ C.Q := by linarith [C.Q1]
  rw [mix_sum]
  by_cases hu : ∀ v ∈ B, Usable (s.A i) s.w s.c (T v) z
  · -- compare with `ub`
    have h1 : ∀ x, Λ x * ∑ y, Λ' x y * ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y)
        ≤ Λ x * (Γ ^ B.card * ∏ v ∈ B, P.ub s i (P.kp z) v (j v) (T v) z x) := fun x => by
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have ub0 : 0 ≤ ∏ v ∈ B, P.ub s i (P.kp z) v (j v) (T v) z x :=
        prod_nonneg fun v _ => I.ub0 (kp0 z) _ _ _ _ _
      by_cases ha : ∀ v ∈ B, ∀ r ∈ T v, r ∈ (P.step s i x).A (i + 1) → z r = (P.step s i x).w r
      · refine ((hr x hx).up B j T z hT).trans (le_of_eq ?_)
        congr 1
        exact prod_congr rfl fun v hv => pot_new hi (hT v) (ha v hv)
      · push Not at ha
        obtain ⟨v, hv, r, h1, h2, h3⟩ := ha
        refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_))
          (mul_nonneg (pow_nonneg Γ0 _) ub0)
        by_cases hy : Λ' x y = 0
        · rw [hy, zero_mul]
        · have h4 := (hr x hx).fil y hy r (State.mem_A.1 h2)
          have h5 : ¬ ∀ r ∈ T v, y r = z r := fun h => h3 ((h r h1).symm.trans h4)
          rw [prod_eq_zero hv (by rw [ind_false h5, zero_mul]), mul_zero]
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    -- the law of the round
    have hd : Dep (B.biUnion (P.dv s i)) fun x => ∏ v ∈ B, P.ub s i (P.kp z) v (j v) (T v) z x :=
      Dep.prod B fun v hv => (ub_dep _ _ _ _ _).mono fun u hu => mem_biUnion.2 ⟨v, hv, hu⟩
    have h2 := hΛ _ _ (fun x => prod_nonneg fun v _ => I.ub0 (kp0 z) v (j v) (T v) z x) hd
    have hcard : (B.biUnion (P.dv s i)).card ≤ C.m * B.card := by
      rw [mul_comm]
      refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
      have h3 := (card_le_card ((dv_nb v).trans (nb_nb2 v)) : (P.dv s i v).card
        ≤ (P.nb2 s i v).card)
      have h4 : (P.nb2 s i v).card ≤ C.m := by exact_mod_cast (I.nb2_card hi.le v).trans C.hm
      exact h3.trans h4
    have h3 : (1 + 4 * C.m * C.p₀) ^ (B.biUnion (P.dv s i)).card ≤ C.Q ^ B.card := by
      unfold Cst.Rare.Q
      rw [← pow_mul]
      exact pow_le_pow_right₀ C.one_le hcard
    have h4 : (I.sys hi.le).E (fun x => ∏ v ∈ B, P.ub s i (P.kp z) v (j v) (T v) z x)
        ≤ ∏ v ∈ B, P.pot s i (P.kp z) v (j v) (T v) z := by
      have hne := wnn P
      refine le_trans (le_of_eq ?_) (((I.sys hi.le).E_seq P.rk P.inj
        (F := fun v x => if v ∈ B then P.ub s i (P.kp z) v (j v) (T v) z x else 1)
        (b := fun v => if v ∈ B then P.pot s i (P.kp z) v (j v) (T v) z else 1)
        (fun v x => ?_) (fun v => ?_) (fun v x => ?_) B hne).trans (le_of_eq ?_))
      · congr 1; funext x
        exact prod_congr rfl fun v hv => by rw [ite_eq_left hv]
      · beta_reduce; split_ifs
        · exact I.ub0 (kp0 z) _ _ _ _ _
        · exact zero_le_one
      · intro x x' hx
        beta_reduce; split_ifs
        · exact ub_dep _ _ _ _ _ _ _ fun u hu => hx u (dv_upto _ hu)
        · rfl
      · by_cases hv : v ∈ B
        · simp only [hv, ite_true]
          exact I.ub_mean hi (kp0 z) (fun r => kp3 z i r) (hT v) (hu v hv) (fun r hr => by
            have h5 := (mem_act.1 (mem_inter.1 hr).2).2
            refine (I.chi r (z r) h5.ge).trans (le_of_eq ?_)
            unfold kp; rw [min_eq_left hi.le]) x
        · simp only [hv, ite_false]
          exact ((I.sys hi.le).Av_const v 1 x).le
      · exact prod_congr rfl fun v hv => by rw [ite_eq_left hv]
    calc _ = Γ ^ B.card * ∑ x, Λ x * ∏ v ∈ B, P.ub s i (P.kp z) v (j v) (T v) z x := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ Γ ^ B.card * (C.Q ^ B.card * ∏ v ∈ B, P.pot s i (P.kp z) v (j v) (T v) z) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (pow_nonneg Γ0 _)
          exact mul_le_mul h3 h4 (Sys.E0 _ fun x => prod_nonneg fun v _ => I.ub0 (kp0 z) _ _ _ _ _)
            (pow_nonneg Q0 _)
      _ = _ := by rw [mul_pow]; ring
  · -- the word is not possible
    push Not at hu
    obtain ⟨v, hv, hu⟩ := hu
    refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_))
      (mul_nonneg (pow_nonneg (mul_nonneg Q0 Γ0) _) p0)
    by_cases hx : Λ x = 0
    · rw [hx, zero_mul]
    rw [sum_eq_zero, mul_zero]
    intro y _
    by_cases hy : Λ' x y = 0
    · rw [hy, zero_mul]
    · have h5 : ¬ ∀ r ∈ T v, y r = z r := fun h => hu (I.usable_old hi (hq x hx) (fun r hr' => by
        rw [← h r hr']
        refine ⟨fun hA => (hr x hx).fil y hy r (State.mem_A.1 hA), fun hA => ?_⟩
        refine (hr x hx).alv y hy r ?_
        by_contra h6; exact hA (State.mem_A.2 (not_le.1 h6))))
      rw [prod_eq_zero hv (by rw [ind_false h5, zero_mul]), mul_zero]

end Inv
end Proc
end
end Thick
