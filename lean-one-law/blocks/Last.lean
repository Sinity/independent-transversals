import Lower

/-!
# The last step

All rows that are still empty are left over. All blocks choose labels for them at once, and the
local lemma excludes the conflicts between two blocks ((30) of the paper).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Proc R V L J}

/-- loss of the local lemma in the last step -/
def GT (P : Proc R V L J) : ℝ := Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p)

/-- the word after the last choice -/
def res (P : Proc R V L J) (s : State R L) (x : V → R → L) (r : R) : L :=
  if s.ρ r = P.a.T then x (P.β r) r else s.w r

/-- the same for one block -/
def rv (P : Proc R V L J) (s : State R L) (y : R → L) (r : R) : L :=
  if s.ρ r = P.a.T then y r else s.w r

/-- a conflict between labels that can be chosen in the last step -/
def val (P : Proc R V L J) (s : State R L) (a b : R × L) : Prop :=
  s.ρ a.1 = P.a.T ∧ s.ρ b.1 = P.a.T ∧ s.c a.1 a.2 ≠ 0 ∧ s.c b.1 b.2 ≠ 0 ∧ P.X a.1 a.2 b.1 b.2

namespace Inv
lemma vl_le {i : ℕ} {s : State R L} (I : P.Inv i s) {r : R} (hr : i ≤ s.ρ r) (t : L) :
    P.vl s i r t ≤ P.a.K' + 1 := by
  have hB : r ∈ P.Bl (P.β r) := mem_Bl.2 rfl
  have hη := I.eta hB hr
  refine add_le_add ?_ (P.a.ξ1 _ ((card_le_card sdiff_subset).trans (P.size _)))
  unfold rat
  rw [div_le_iff₀ (I.M0 _)]
  refine le_trans (P.S.E_le_of fun y' => ?_) (P.a.KK.trans
    (mul_le_mul_of_nonneg_left hη (by linarith [P.a.K'1])))
  beta_reduce; rw [mul_one]; exact P.φK _ _

variable {s : State R L} (I : P.Inv P.a.T s)
include I

/-- probability of a label -/
def pr (P : Proc R V L J) (s : State R L) (a : R × L) : ℝ :=
  ∑ y, P.q s P.a.T (P.β a.1) y * ind (y a.1 = a.2)

lemma pr0 (a : R × L) : 0 ≤ pr P s a :=
  sum_nonneg fun y _ => mul_nonneg (I.q0 _ y) (ind_nonneg _)

lemma pr_le {b : R × L} (h : s.ρ b.1 = P.a.T) (hc : s.c b.1 b.2 ≠ 0) :
    pr P s b ≤ 5 / 3 * (P.a.K' + 1) / P.a.D := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have hK := P.a.K'1
  have h1 := I.row le_rfl (v := P.β b.1) (r := b.1) (mem_act.2 ⟨rfl, h⟩) b.2 hc
  refine h1.trans ?_
  have h2 := P.a.kap_le (le_refl P.a.T) zero_le_one le_rfl
  have h3 := vl_le I (r := b.1) h.ge b.2
  have e0 := P.a.ε0
  have e1 := P.a.ε1
  have k0 := P.a.kap_nonneg (le_refl P.a.T) 1
  calc _ ≤ (1 + 2 * P.a.ε) * (3 / (2 * P.a.D)) * (P.a.K' + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h3 (I.vl0 _ _) (by positivity)
    _ ≤ (10 / 9) * (3 / (2 * P.a.D)) * (P.a.K' + 1) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by linarith)
    _ = _ := by field_simp; ring

/-- sum over the neighbours -/
lemma nbr_sum {a : R × L} : ∑ b, ind (P.val s a b) * pr P s b ≤ 5 * (P.a.K' + 1) * P.a.p := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have hK := P.a.K'1
  have p0 := P.a.p0
  by_cases ha : s.ρ a.1 = P.a.T ∧ s.c a.1 a.2 ≠ 0
  · have h1 := I.O a.1 a.2 ha.1.ge ha.2
    have h2 : ∑ b, ind (P.val s a b) ≤ P.OO s P.a.T a.1 a.2 := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun r _ => sum_le_sum fun t _ => ?_
      by_cases h : P.val s a (r, t)
      · obtain ⟨_, h3, _, h4, h5⟩ := h
        rw [ind_true (⟨h3.ge, h4, h5⟩ : P.a.T ≤ s.ρ r ∧ s.c r t ≠ 0 ∧ P.X a.1 a.2 r t),
          ite_eq_left h3, mul_one]
        exact ind_le_one _
      · rw [ind_false h]
        exact mul_nonneg (ind_nonneg _) (by split_ifs <;> linarith)
    have h3 : ∀ b, ind (P.val s a b) * pr P s b
        ≤ ind (P.val s a b) * (5 / 3 * (P.a.K' + 1) / P.a.D) := fun b => by
      by_cases h : P.val s a b
      · exact mul_le_mul_of_nonneg_left (I.pr_le h.2.1 h.2.2.2.1) (ind_nonneg _)
      · rw [ind_false h, zero_mul, zero_mul]
    refine (sum_le_sum fun b _ => h3 b).trans ?_
    rw [← sum_mul]
    have h4 : ∑ b, ind (P.val s a b) ≤ 3 * (P.a.p * P.a.D) := by
      refine (h2.trans h1).trans ?_
      rw [P.a.hT]; linarith
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    field_simp
  · refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) (by positivity)
    rw [ind_false (fun h => ha ⟨h.1, h.2.2.1⟩), zero_mul]

/-- weights for the local lemma -/
def wx (P : Proc R V L J) (s : State R L) (e : (R × L) × R × L) : ℝ :=
  ind (P.val s e.1 e.2) * (2 * pr P s e.1 * pr P s e.2)

lemma wx0 (e : (R × L) × R × L) : 0 ≤ wx P s e :=
  mul_nonneg (ind_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (I.pr0 _)) (I.pr0 _))

omit I [Fintype J] in
lemma val_symm {a b : R × L} (h : P.val s a b) : P.val s b a :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, P.symm _ _ _ _ h.2.2.2.2⟩

lemma wx_sum (v : V) : ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v), wx P s e
    ≤ 10 * P.a.k * (P.a.K' + 1) * P.a.p := by
  have hK := P.a.K'1
  have p0 := P.a.p0
  have h1 : ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v), wx P s e
      = ∑ a, ∑ b, ind (P.β a.1 = v) * wx P s (a, b) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h : P.β a.1 = v
    · simp [h, ind]
    · simp [h, ind]
  rw [h1]
  have h2 : ∀ a : R × L, ∑ b, ind (P.β a.1 = v) * wx P s (a, b)
      ≤ ind (a.1 ∈ P.act s P.a.T v) * pr P s a * (10 * (P.a.K' + 1) * P.a.p) := fun a => by
    by_cases h : a.1 ∈ P.act s P.a.T v
    · have h3 := mem_act.1 h
      rw [ind_true h, ind_true h3.1, one_mul]
      have h4 := mul_le_mul_of_nonneg_left (I.nbr_sum (a := a))
        (mul_nonneg zero_le_two (I.pr0 a))
      rw [mul_sum] at h4
      refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq (by ring)))
      refine sum_congr rfl fun b _ => ?_
      unfold wx; ring
    · rw [ind_false h, zero_mul, zero_mul]
      refine le_of_eq (sum_eq_zero fun b _ => ?_)
      by_cases h3 : P.β a.1 = v
      · have h4 : ¬ P.val s a b := fun h5 => h (mem_act.2 ⟨h3, h5.1⟩)
        unfold wx; rw [ind_false h4]; ring
      · rw [ind_false h3, zero_mul]
  refine (sum_le_sum fun a _ => h2 a).trans ?_
  rw [← sum_mul, Fintype.sum_prod_type]
  have h3 : ∑ r, ∑ t, ind (r ∈ P.act s P.a.T v) * pr P s (r, t) ≤ P.a.k := by
    have h4 : ∀ r, ∑ t, ind (r ∈ P.act s P.a.T v) * pr P s (r, t)
        = ind (r ∈ P.act s P.a.T v) := fun r => by
      rw [← mul_sum]
      have : ∑ t, pr P s (r, t) = 1 := by
        unfold pr
        rw [sum_comm]
        simp only [← mul_sum]
        have h5 : ∀ y : R → L, ∑ t, ind (y r = t) = 1 := fun y => by simp [ind]
        simp only [h5, mul_one]
        exact I.q1 le_rfl _
      rw [this, mul_one]
    simp only [h4]
    have : ∑ r, ind (r ∈ P.act s P.a.T v) = (P.act s P.a.T v).card := by
      rw [← sum_subset (subset_univ (P.act s P.a.T v)) fun r _ h => ind_false h,
        sum_congr rfl fun r hr => ind_true hr]
      simp
    rw [this]
    exact_mod_cast act_card s P.a.T v
  have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 10 * (P.a.K' + 1) * P.a.p)
  linarith

omit I in
lemma g1' : 10 * P.a.k * (P.a.K' + 1) * P.a.p ≤ 5 / 96 := by linarith [P.a.g1]

/-- **The law of the last choices.** -/
theorem last_law : ∃ Λ : (V → R → L) → ℝ, (∀ x, 0 ≤ Λ x) ∧ ∑ x, Λ x = 1 ∧
    (∀ x, Λ x ≠ 0 → ∀ r r', ¬ P.X r (P.res s x r) r' (P.res s x r')) ∧
    (∀ x, Λ x ≠ 0 → ∀ v, P.q s P.a.T v (x v) ≠ 0) ∧
    ∀ (A : Finset V) (f : (V → R → L) → ℝ), (∀ x, 0 ≤ f x) → Dep A f →
      ∑ x, Λ x * f x ≤ P.GT ^ A.card * (I.sys le_rfl).E f := by
  have hK := P.a.K'1
  have p0 := P.a.p0
  have hG0 : 0 ≤ 48 * P.a.k * (P.a.K' + 1) * P.a.p := by positivity
  have hG := g1' (P := P)
  let B : (R × L) × R × L → (V → R → L) → Prop := fun e x =>
    P.val s e.1 e.2 ∧ x (P.β e.1.1) e.1.1 = e.1.2 ∧ x (P.β e.2.1) e.2.1 = e.2.2
  let vb : (R × L) × R × L → Finset V := fun e => {P.β e.1.1, P.β e.2.1}
  have x1 : ∀ e, wx P s e ≤ 5 / 96 := fun e => by
    refine le_trans ?_ ((I.wx_sum (P.β e.1.1)).trans hG)
    exact single_le_sum (f := wx P s) (fun e _ => I.wx0 e) (mem_filter.2 ⟨mem_univ _, rfl⟩)
  have GT1 : 1 ≤ P.GT := Real.one_le_exp hG0
  have GT2 : P.GT ^ 2 ≤ 2 := by
    unfold GT
    rw [← Real.exp_nat_mul]
    have h1 : ((2 : ℕ) : ℝ) * (48 * P.a.k * (P.a.K' + 1) * P.a.p) ≤ 1 / 2 := by
      push_cast; linarith [P.a.g1]
    refine (Real.exp_le_exp.2 h1).trans ?_
    refine (exp_le_quad (by rw [abs_of_nonneg] <;> norm_num)).trans (by norm_num)
  have W1 : ∀ v, ∏ e ∈ univ.filter (fun e => v ∈ vb e), (1 - wx P s e)⁻¹ ≤ P.GT := by
    intro v
    have e1 : ∀ e, (1 - wx P s e)⁻¹ ≤ Real.exp (2 * wx P s e) := fun e => by
      have a0 := I.wx0 e
      have a1 := x1 e
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have := Real.add_one_le_exp (2 * wx P s e)
      nlinarith
    refine (prod_le_prod₀ (fun e _ => inv_nonneg.2 (by linarith [x1 e])) fun e _ => e1 e).trans ?_
    rw [← Real.exp_sum, ← mul_sum]
    refine Real.exp_le_exp.2 ?_
    have e2 : ∑ e ∈ univ.filter (fun e => v ∈ vb e), wx P s e
        ≤ ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v), wx P s e
          + ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.2.1 = v), wx P s e := by
      have : univ.filter (fun e => v ∈ vb e)
          = univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v)
            ∪ univ.filter (fun e : (R × L) × R × L => P.β e.2.1 = v) := by
        ext e; simp [vb, eq_comm]
      rw [this]
      have h := sum_union_inter (f := wx P s)
        (s₁ := univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v))
        (s₂ := univ.filter (fun e : (R × L) × R × L => P.β e.2.1 = v))
      have : 0 ≤ ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v)
          ∩ univ.filter (fun e : (R × L) × R × L => P.β e.2.1 = v), wx P s e :=
        sum_nonneg fun e _ => I.wx0 e
      linarith
    have e3 : ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.2.1 = v), wx P s e
        = ∑ e ∈ univ.filter (fun e : (R × L) × R × L => P.β e.1.1 = v), wx P s e := by
      rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.prodComm (R × L) (R × L))]
      refine sum_congr rfl fun e _ => ?_
      have : wx P s (Equiv.prodComm _ _ e) = wx P s e := by
        unfold wx
        have : P.val s (Equiv.prodComm _ _ e).1 (Equiv.prodComm _ _ e).2 ↔ P.val s e.1 e.2 :=
          ⟨val_symm, val_symm⟩
        rw [ind_congr this]
        change _ * (2 * pr P s e.2 * pr P s e.1) = _
        ring
      rw [this]; rfl
    have e4 := I.wx_sum v
    rw [e3] at e2
    have : 0 ≤ P.a.k * (P.a.K' + 1) * P.a.p := by positivity
    linarith
  have W2 : ∀ e, (I.sys le_rfl).Pr (B e) * ∏ _v ∈ vb e, P.GT ≤ wx P s e := by
    intro e
    have g2 : ∏ _v ∈ vb e, P.GT ≤ 2 := by
      rw [prod_const]
      exact (pow_le_pow_right₀ GT1 card_le_two).trans GT2
    have g0 : 0 ≤ ∏ _v ∈ vb e, P.GT := prod_nonneg fun _ _ => by linarith
    by_cases hv : P.val s e.1 e.2
    · have hne : P.β e.1.1 ≠ P.β e.2.1 := P.out _ _ _ _ hv.2.2.2.2
      have h1 : (I.sys le_rfl).Pr (B e) = pr P s e.1 * pr P s e.2 := by
        have h2 : (I.sys le_rfl).Pr (B e) = (I.sys le_rfl).E fun x =>
            ind (x (P.β e.1.1) e.1.1 = e.1.2) * ind (x (P.β e.2.1) e.2.1 = e.2.2) := by
          unfold Sys.Pr; congr 1; funext x
          rw [← ind_and]; exact ind_congr (by simp [B, hv])
        rw [h2, (I.sys le_rfl).E_indep (A := {P.β e.1.1}) (B := {P.β e.2.1})
          (by simpa using hne) (F := fun x => ind (x (P.β e.1.1) e.1.1 = e.1.2))
          (G := fun x => ind (x (P.β e.2.1) e.2.1 = e.2.2))]
        · congr 1
          · exact (I.sys le_rfl).E_row (P.β e.1.1) fun y => ind (y e.1.1 = e.1.2)
          · exact (I.sys le_rfl).E_row (P.β e.2.1) fun y => ind (y e.2.1 = e.2.2)
        · intro x x' h; beta_reduce; rw [h _ (mem_singleton_self _)]
        · intro x x' h; beta_reduce; rw [h _ (mem_singleton_self _)]
      rw [h1]
      unfold wx
      rw [ind_true hv, one_mul]
      have := mul_le_mul_of_nonneg_left g2 (mul_nonneg (I.pr0 e.1) (I.pr0 e.2))
      linarith
    · have h1 : (I.sys le_rfl).Pr (B e) = 0 := by
        unfold Sys.Pr
        rw [← (I.sys le_rfl).E_const 0]
        congr 1; funext x
        exact ind_false fun h => hv h.1
      rw [h1, zero_mul]; exact I.wx0 e
  obtain ⟨Λ, h0, h1, h2, h3⟩ := (I.sys le_rfl).exists_law B vb (wx P s) (fun _ => P.GT)
    (fun e x x' h => by
      refine ind_congr (and_congr_right fun _ => ?_)
      rw [h (P.β e.1.1) (by simp [vb]), h (P.β e.2.1) (by simp [vb])]) I.wx0
    (fun e => by linarith [x1 e]) W1 W2
  refine ⟨Λ, h0, h1, fun x hx r r' hX => ?_, fun x hx => (h2 x hx).2, fun A f f0 fd => ?_⟩
  · -- no conflicts
    have hq := (h2 x hx).2
    have al : ∀ r, s.ρ r = P.a.T → s.c r (x (P.β r) r) ≠ 0 := fun r hr =>
      I.q_alive (hq _) (mem_act.2 ⟨rfl, hr⟩)
    have lt : ∀ r, s.ρ r ≠ P.a.T → s.ρ r < P.a.T := fun r h => lt_of_le_of_ne (I.rT r) h
    unfold res at hX
    by_cases a1 : s.ρ r = P.a.T <;> by_cases a2 : s.ρ r' = P.a.T
    · rw [ite_eq_left a1, ite_eq_left a2] at hX
      exact (h2 x hx).1 ((r, x (P.β r) r), r', x (P.β r') r')
        ⟨⟨a1, a2, al r a1, al r' a2, hX⟩, rfl, rfl⟩
    · rw [ite_eq_left a1, ite_eq_right a2] at hX
      exact I.fal r' r _ (lt r' a2) a1.ge (al r a1) (P.symm _ _ _ _ hX)
    · rw [ite_eq_right a1, ite_eq_left a2] at hX
      exact I.fal r r' _ (lt r a1) a2.ge (al r' a2) hX
    · rw [ite_eq_right a1, ite_eq_right a2] at hX
      exact I.fil r r' (lt r a1) (lt r' a2) hX
  · have := h3 A f f0 fd
    rwa [prod_const] at this

end Inv
end Proc
end
end Thick
