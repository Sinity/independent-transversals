import Pointwise.LocalLemma
import Pointwise.System

/-!
# One round (Lemma 2.6): the variables and the bad events

Each row with a list chooses each label of it with probability `ε / length`, or no label (`none`).
Each label has a coin such that the expected number of causes that kill it is exactly
`x = ε D' / L`. This file proves the hypotheses of the local lemma.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- the law on `Option α` with the weights `f` on `α` -/
def optLaw (f : α → ℝ) (f0 : ∀ a, 0 ≤ f a) (f1 : ∑ a, f a ≤ 1) : Law (Option α) where
  w o := o.elim (1 - ∑ a, f a) f
  nonneg o := by cases o <;> simp [f0, f1]
  total := by rw [Fintype.sum_option]; simp

lemma optLaw_E {f : α → ℝ} {f0 : ∀ a, 0 ≤ f a} {f1 : ∑ a, f a ≤ 1} (g : Option α → ℝ) :
    (optLaw f f0 f1).E g = (1 - ∑ a, f a) * g none + ∑ a, f a * g (some a) := by
  unfold Law.E optLaw; rw [Fintype.sum_option]; rfl

/-- the data of a round -/
structure Rd (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] where
  G : SimpleGraph (ι × α)
  Λ : ι → Finset α
  ε : ℝ
  D : ℝ
  L : ℝ
  D' : ℝ
  s : ℝ
  hrow : ∀ r a b, ¬ G.Adj (r, a) (r, b)
  inv : Inv G L (3 * D) D' s Λ
  ε0 : 0 < ε
  ε1 : ε ≤ 1 / 1000
  D1 : 1 ≤ D
  LD : D / 2 ≤ L
  LU : L ≤ 3 * D
  DL : D' ≤ L
  D0 : 0 ≤ D'
  s1 : 1 ≤ s
  sε : s ≤ ε * L
  small : 100 * D ^ 3 * Real.exp (-(ε ^ 4 * D / s)) ≤ ε ^ 2

namespace Rd
variable (R : Rd ι α)

/-- mean number of causes that kill a label -/
def x : ℝ := R.ε * R.D' / R.L
/-- allowed deviation -/
def lam : ℝ := 400 * R.ε ^ 2 * R.D
/-- factor of the local lemma -/
def q : ℝ := Real.exp (50 * R.ε ^ 2)
/-- probability of a large deviation -/
def y : ℝ := Real.exp (-(R.ε ^ 4 * R.D / R.s))
/-- length of a list -/
def c (r : ι) : ℝ := #(R.Λ r)
/-- conflict in the lists -/
def cf (u v : ι × α) : Prop := conf R.G R.Λ u v

lemma D0' : 0 < R.D := by linarith [R.D1]
lemma L0 : 0 < R.L := by linarith [R.LD, R.D0']
lemma x0 : 0 ≤ R.x := div_nonneg (mul_nonneg R.ε0.le R.D0) R.L0.le
lemma x_le : R.x ≤ R.ε := by
  unfold x; rw [div_le_iff₀ R.L0]; exact mul_le_mul_of_nonneg_left R.DL R.ε0.le
lemma y0 : 0 ≤ R.y := (Real.exp_pos _).le
lemma ε2 : R.ε ^ 2 ≤ 1 / 1000 * R.ε := by nlinarith [R.ε0, R.ε1]
lemma ε3 : R.ε ^ 2 ≤ 1 / 1000000 := by nlinarith [R.ε0, R.ε1, R.ε2]
lemma y_small : 54 * R.D ^ 3 * R.y ≤ R.ε ^ 2 := by
  have h := R.small
  have : 0 ≤ R.D ^ 3 * R.y := mul_nonneg (pow_nonneg R.D0'.le 3) R.y0
  change 100 * R.D ^ 3 * R.y ≤ _ at h
  linarith
lemma y_small2 : 18 * R.D ^ 2 * R.y ≤ R.ε ^ 2 := by
  refine le_trans ?_ R.y_small
  have h1 : R.D ^ 2 ≤ R.D ^ 3 := pow_le_pow_right₀ R.D1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h1 R.y0, mul_nonneg (sq_nonneg R.D) R.y0]
lemma y_small1 : R.y ≤ R.ε ^ 2 := by
  refine le_trans ?_ R.y_small2
  have h1 : 1 ≤ R.D ^ 2 := one_le_pow₀ R.D1
  nlinarith [mul_le_mul_of_nonneg_right h1 R.y0, R.y0]
lemma q1 : 1 ≤ R.q := Real.one_le_exp (by positivity)
lemma q_le : R.q ≤ 1 + 51 * R.ε ^ 2 := by
  have h := R.ε3
  have h0 := sq_nonneg R.ε
  have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 50 * R.ε ^ 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  unfold q; nlinarith
lemma q2 : R.q ^ 2 ≤ 2 := by
  have h1 := R.q_le
  have h2 := R.ε3
  have h3 := R.q1
  nlinarith

lemma low {r : ι} {a : α} (h : a ∈ R.Λ r) : R.L ≤ R.c r :=
  (R.inv.low r).resolve_left (ne_empty_of_mem h)
lemma c0 {r : ι} {a : α} (h : a ∈ R.Λ r) : 0 < R.c r := R.L0.trans_le (R.low h)
lemma rate_le {r : ι} {a : α} (h : a ∈ R.Λ r) : R.ε / R.c r ≤ R.ε / R.L :=
  div_le_div_of_nonneg_left R.ε0.le R.L0 (R.low h)
lemma rate0 (r : ι) : 0 ≤ R.ε / R.c r := div_nonneg R.ε0.le (Nat.cast_nonneg _)
lemma cf_ne {u v : ι × α} (h : R.cf u v) : u.1 ≠ v.1 := fun he => by
  obtain ⟨r, a⟩ := u
  obtain ⟨r', b⟩ := v
  change r = r' at he
  subst he
  exact R.hrow r a b h.2.2

/-! ### The variables -/

/-- weights for the choice of the row `r` -/
def pf (r : ι) (a : α) : ℝ := ind (a ∈ R.Λ r) * (R.ε / R.c r)
lemma pf0 (r : ι) (a : α) : 0 ≤ R.pf r a := mul_nonneg (ind_nonneg _) (R.rate0 r)
lemma pf_mem {r : ι} {a : α} (h : a ∈ R.Λ r) : R.pf r a = R.ε / R.c r := by
  unfold pf; rw [ind_true h, one_mul]
lemma sum_mem (r : ι) : ∑ a, ind (a ∈ R.Λ r) = R.c r := by
  rw [sum_ind]; unfold c; congr 2; ext a; simp
lemma sum_pf {r : ι} {a : α} (h : a ∈ R.Λ r) : ∑ a, R.pf r a = R.ε := by
  unfold pf; rw [← sum_mul, R.sum_mem, mul_div_cancel₀ _ (R.c0 h).ne']
lemma sum_pf_le (r : ι) : ∑ a, R.pf r a ≤ 1 := by
  rcases (R.Λ r).eq_empty_or_nonempty with h | ⟨a, h⟩
  · have : ∀ a, R.pf r a = 0 := fun a => by unfold pf; rw [h, ind_false (notMem_empty a), zero_mul]
    simp [this]
  · rw [R.sum_pf h]; linarith [R.ε1]

/-- probability of the coin at the label `u` -/
def θ (u : ι × α) : ℝ :=
  ind (u.2 ∈ R.Λ u.1) * (R.x - ∑ v, ind (R.cf u v) * (R.ε / R.c v.1))

lemma mean_le (u : ι × α) : ∑ v, ind (R.cf u v) * (R.ε / R.c v.1) ≤ R.x := by
  calc _ ≤ ∑ v, ind (R.cf u v) * (R.ε / R.L) := by
        refine sum_le_sum fun v _ => ?_
        by_cases h : R.cf u v
        · exact mul_le_mul_of_nonneg_left (R.rate_le h.2.1) (ind_nonneg _)
        · rw [ind_false h, zero_mul, zero_mul]
    _ = deg R.G R.Λ u * (R.ε / R.L) := by rw [← sum_mul]; rfl
    _ ≤ R.D' * (R.ε / R.L) :=
        mul_le_mul_of_nonneg_right (R.inv.deg u) (div_nonneg R.ε0.le R.L0.le)
    _ = R.x := by unfold x; ring

lemma θ0 (u : ι × α) : 0 ≤ R.θ u :=
  mul_nonneg (ind_nonneg _) (sub_nonneg.2 (R.mean_le u))
lemma θ_le (u : ι × α) : R.θ u ≤ R.x := by
  have h : 0 ≤ ∑ v, ind (R.cf u v) * (R.ε / R.c v.1) :=
    sum_nonneg fun v _ => mul_nonneg (ind_nonneg _) (R.rate0 _)
  have h1 := ind_le_one (u.2 ∈ R.Λ u.1)
  have h2 := ind_nonneg (u.2 ∈ R.Λ u.1)
  have h3 := sub_nonneg.2 (R.mean_le u)
  unfold θ; nlinarith

/-- weights for the coin -/
def cw (u : ι × α) (a : α) : ℝ := ind (a = u.2) * R.θ u
lemma cw0 (u : ι × α) (a : α) : 0 ≤ R.cw u a := mul_nonneg (ind_nonneg _) (R.θ0 u)
lemma sum_cw (u : ι × α) : ∑ a, R.cw u a = R.θ u := sum_ind_eq u.2 fun _ => R.θ u

/-- the laws of the variables: choices of the rows and coins of the labels -/
def p : ι ⊕ (ι × α) → Law (Option α)
  | .inl r => optLaw (R.pf r) (R.pf0 r) (R.sum_pf_le r)
  | .inr u => optLaw (R.cw u) (R.cw0 u)
      (by rw [R.sum_cw]; linarith [R.θ_le u, R.x_le, R.ε1])

lemma p_some {r : ι} {a : α} (h : a ∈ R.Λ r) :
    (R.p (.inl r)).E (fun o => ind (o = some a)) = R.ε / R.c r := by
  rw [Law.E_ind_eq]; exact R.pf_mem h
lemma p_none {r : ι} {a : α} (h : a ∈ R.Λ r) :
    (R.p (.inl r)).E (fun o => ind (o = none)) = 1 - R.ε := by
  rw [Law.E_ind_eq]
  change 1 - ∑ a, R.pf r a = _
  rw [R.sum_pf h]
lemma p_supp {r : ι} {a : α} (h : (R.p (.inl r)).w (some a) ≠ 0) : a ∈ R.Λ r := by
  by_contra h1
  refine h ?_
  change R.pf r a = 0
  unfold pf; rw [ind_false h1, zero_mul]

/-! ### Killed labels -/

/-- the value `o` of the variable `v` kills the label `u` -/
def kl (u : ι × α) : ι ⊕ (ι × α) → Option α → Prop
  | .inl r, o => ∃ b, o = some b ∧ R.cf u (r, b)
  | .inr w, o => w = u ∧ u.2 ∈ R.Λ u.1 ∧ o ≠ none

/-- probability of a cause -/
def Kp (u : ι × α) (v : ι ⊕ (ι × α)) : ℝ := (R.p v).E fun o => ind (R.kl u v o)

lemma Kp0 (u : ι × α) (v : ι ⊕ (ι × α)) : 0 ≤ R.Kp u v := Law.E_nonneg _ fun _ => ind_nonneg _

lemma kl_some (u : ι × α) (r : ι) (b : α) : R.kl u (.inl r) (some b) ↔ R.cf u (r, b) := by
  constructor
  · rintro ⟨b', h, h'⟩; rwa [Option.some_inj.1 h]
  · exact fun h => ⟨b, rfl, h⟩
lemma kl_none (u : ι × α) (r : ι) : ¬ R.kl u (.inl r) none := fun ⟨b, h, _⟩ => by simp at h

lemma Kp_row (u : ι × α) (r : ι) : R.Kp u (.inl r) = ldeg R.G R.Λ u r * (R.ε / R.c r) := by
  unfold Kp p
  rw [optLaw_E]
  simp only [ind_false (R.kl_none u r), mul_zero, zero_add]
  unfold Pointwise.ldeg
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [ind_congr (R.kl_some u r b)]
  by_cases h : R.cf u (r, b)
  · rw [R.pf_mem h.2.1, ind_true h, ind_true (show conf R.G R.Λ u (r, b) from h)]; ring
  · rw [ind_false h, ind_false (show ¬ conf R.G R.Λ u (r, b) from h)]; ring

lemma Kp_coin {u : ι × α} (hu : u.2 ∈ R.Λ u.1) (w : ι × α) :
    R.Kp u (.inr w) = ind (w = u) * R.θ u := by
  unfold Kp p
  rw [optLaw_E]
  have h1 : ¬ R.kl u (.inr w) none := fun h => h.2.2 rfl
  have h2 : ∀ a, R.kl u (.inr w) (some a) ↔ w = u := fun a =>
    ⟨fun h => h.1, fun h => ⟨h, hu, by simp⟩⟩
  simp only [ind_false h1, mul_zero, zero_add, ind_congr (h2 _)]
  rw [← sum_mul, R.sum_cw]
  by_cases h : w = u
  · rw [h]; ring
  · rw [ind_false h]; ring

lemma sum_Kp {u : ι × α} (hu : u.2 ∈ R.Λ u.1) : ∑ v, R.Kp u v = R.x := by
  rw [Fintype.sum_sum_type]
  simp only [R.Kp_row, R.Kp_coin hu]
  rw [sum_ind_eq u fun _ => R.θ u]
  have h : ∑ r, ldeg R.G R.Λ u r * (R.ε / R.c r) = ∑ v, ind (R.cf u v) * (R.ε / R.c v.1) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ => by unfold Pointwise.ldeg; rw [sum_mul]; rfl
  unfold θ
  rw [h, ind_true hu]; ring

lemma kl_out {u : ι × α} (hu : u.2 ∉ R.Λ u.1) (v : ι ⊕ (ι × α)) (o : Option α) :
    ¬ R.kl u v o := by
  rcases v with r | w
  · rintro ⟨b, _, h⟩; exact hu h.1
  · exact fun h => hu h.2.1

/-! ### The bad events -/

/-- number of labels of the row `r` that the value `o` of `v` kills -/
def Zi (r : ι) (v : ι ⊕ (ι × α)) (o : Option α) : ℝ := ∑ a, ind (R.kl (r, a) v o)

/-- number of neighbours of `u` in the row `v`, if this row gets no label -/
def Zj (u : ι × α) : ι ⊕ (ι × α) → Option α → ℝ
  | .inl r, o => ind (o = none) * ldeg R.G R.Λ u r
  | .inr _, _ => 0

/-- indices of the events: conflicts, rows, labels -/
abbrev K (ι α : Type*) := ((ι × α) × (ι × α)) ⊕ (ι ⊕ (ι × α))

/-- the bad events -/
def B : K ι α → (ι ⊕ (ι × α) → Option α) → Prop
  | .inl u, ω => R.cf u.1 u.2 ∧ ω (.inl u.1.1) = some u.1.2 ∧ ω (.inl u.2.1) = some u.2.2
  | .inr (.inl r), ω => R.c r * R.x + R.lam ≤ ∑ v, R.Zi r v (ω v)
  | .inr (.inr u), ω => (1 - R.ε) * R.D' + R.lam ≤ ∑ v, R.Zj u v (ω v)

/-- the variable `v` matters for the event `k` -/
def inv' : K ι α → ι ⊕ (ι × α) → Prop
  | .inl u, v => R.cf u.1 u.2 ∧ (v = .inl u.1.1 ∨ v = .inl u.2.1)
  | .inr (.inl r), .inl r' => ∃ a b, R.cf (r, a) (r', b)
  | .inr (.inl r), .inr w => w.1 = r
  | .inr (.inr u), .inl r' => ∃ b, R.cf u (r', b)
  | .inr (.inr _), .inr _ => False

def vb (k : K ι α) : Finset (ι ⊕ (ι × α)) := univ.filter fun v => R.inv' k v

lemma mem_vb {k : K ι α} {v : ι ⊕ (ι × α)} : v ∈ R.vb k ↔ R.inv' k v := by simp [vb]

/-- the numbers of the local lemma -/
def xx : K ι α → ℝ
  | .inl _ => 2 * (R.ε / R.L) ^ 2
  | .inr _ => R.y

lemma xx0 (k : K ι α) : 0 ≤ R.xx k := by
  rcases k with u | k
  · exact mul_nonneg zero_le_two (sq_nonneg _)
  · exact R.y0

lemma εL : (R.ε / R.L) ^ 2 * R.L * R.D ≤ 2 * R.ε ^ 2 := by
  have h := R.L0
  have : (R.ε / R.L) ^ 2 * R.L * R.D = R.ε ^ 2 * (R.D / R.L) := by field_simp
  rw [this]
  have h1 : R.D / R.L ≤ 2 := by rw [div_le_iff₀ h]; linarith [R.LD]
  nlinarith [sq_nonneg R.ε]

lemma xx1 (k : K ι α) : R.xx k ≤ 1 / 2 := by
  have h := R.ε3
  rcases k with u | k
  · change 2 * (R.ε / R.L) ^ 2 ≤ _
    have h1 : (R.ε / R.L) ^ 2 * (1 / 2) ≤ (R.ε / R.L) ^ 2 * R.L * R.D := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [R.LD, R.D1]
    linarith [R.εL]
  · exact R.y_small1.trans (by linarith)

/-! ### Counting the events at a variable -/

lemma row_deg (r : ι) : ∑ a, deg R.G R.Λ (r, a) ≤ 3 * R.D * R.D' :=
  (Pointwise.row_deg R.inv.deg r).trans (mul_le_mul_of_nonneg_right (R.inv.up r) R.D0)

lemma ind_ex (r r' : ι) : ind (∃ a b, R.cf (r, a) (r', b)) ≤ ∑ a, ∑ b, ind (R.cf (r, a) (r', b)) :=
  (ind_exists_le _).trans (sum_le_sum fun _ _ => ind_exists_le _)

lemma count_rows (r : ι) : ∑ r', ind (∃ a b, R.cf (r', a) (r, b)) ≤ 3 * R.D * R.D' := by
  refine (sum_le_sum fun r' _ => R.ind_ex r' r).trans (le_trans (le_of_eq ?_) (R.row_deg r))
  rw [← Fintype.sum_prod_type' (f := fun r' a => ∑ b, ind (R.cf (r', a) (r, b))), sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ind_congr conf_comm

lemma count_labels (r : ι) : ∑ u, ind (∃ b, R.cf u (r, b)) ≤ 3 * R.D * R.D' := by
  refine (sum_le_sum fun u _ => ind_exists_le _).trans (le_trans (le_of_eq ?_) (R.row_deg r))
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ind_congr conf_comm

/-- the deviations that involve a row -/
lemma count_row (r : ι) : ∑ k, ind (R.inv' (.inr k) (.inl r)) ≤ 18 * R.D ^ 2 := by
  rw [Fintype.sum_sum_type]
  have h1 := R.count_rows r
  have h2 := R.count_labels r
  have h3 : 3 * R.D * R.D' ≤ 9 * R.D ^ 2 := by nlinarith [R.DL, R.LU, R.D0']
  calc _ ≤ 3 * R.D * R.D' + 3 * R.D * R.D' := add_le_add h1 h2
    _ ≤ _ := by linarith

/-- the deviations that involve a coin -/
lemma count_coin (w : ι × α) : ∑ k, ind (R.inv' (.inr k) (.inr w)) ≤ 1 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ r, ind (R.inv' (.inr (.inl r)) (.inr w)) = 1 := by
    rw [← sum_ind_eq w.1 fun _ => (1 : ℝ)]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_one]; exact ind_congr ⟨fun h => h.symm, fun h => h.symm⟩
  have h2 : ∑ u, ind (R.inv' (.inr (.inr u)) (.inr w)) = 0 :=
    sum_eq_zero fun u _ => ind_false id
  rw [h1, h2, add_zero]

/-- the conflicts that involve a row -/
lemma count_conf (r : ι) : ∑ u, ind (R.inv' (.inl u) (.inl r)) ≤ 6 * R.D * R.D' := by
  have h : ∀ u : (ι × α) × (ι × α), ind (R.inv' (.inl u) (.inl r))
      ≤ ind (r = u.1.1) * ind (R.cf u.1 u.2) + ind (r = u.2.1) * ind (R.cf u.1 u.2) := fun u => by
    rw [← ind_and, ← ind_and]
    by_cases h : R.inv' (.inl u) (.inl r)
    · rw [ind_true h]
      rcases h.2 with h' | h'
      · rw [ind_true (⟨Sum.inl_injective h', h.1⟩ : r = u.1.1 ∧ R.cf u.1 u.2)]
        linarith [ind_nonneg (r = u.2.1 ∧ R.cf u.1 u.2)]
      · rw [ind_true (⟨Sum.inl_injective h', h.1⟩ : r = u.2.1 ∧ R.cf u.1 u.2)]
        linarith [ind_nonneg (r = u.1.1 ∧ R.cf u.1 u.2)]
    · rw [ind_false h]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  have e : ∀ f : ι × α → ℝ, ∑ u : ι × α, ind (r = u.1) * f u = ∑ a, f (r, a) := fun f => by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    rw [← sum_ind_eq r fun r' => ∑ a, f (r', a)]
    exact sum_congr rfl fun r' _ => by rw [ind_congr (eq_comm (a := r) (b := r'))]
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [sum_add_distrib]
  have h1 : ∑ u : (ι × α) × (ι × α), ind (r = u.1.1) * ind (R.cf u.1 u.2) ≤ 3 * R.D * R.D' := by
    refine le_trans (le_of_eq ?_) (R.row_deg r)
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    exact e fun u => ∑ v, ind (R.cf u v)
  have h2 : ∑ u : (ι × α) × (ι × α), ind (r = u.2.1) * ind (R.cf u.1 u.2) ≤ 3 * R.D * R.D' := by
    refine le_trans (le_of_eq ?_) (R.row_deg r)
    rw [Fintype.sum_prod_type_right]
    simp only [← mul_sum]
    refine (e fun u => ∑ v, ind (R.cf v u)).trans ?_
    exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => ind_congr conf_comm
  linarith

lemma sum_filter_ind {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] (f : κ → ℝ) :
    ∑ k with P k, f k = ∑ k, ind (P k) * f k := by
  rw [sum_filter]
  exact sum_congr rfl fun k _ => by unfold ind; split_ifs <;> simp

/-- The numbers `xx` at one variable add up to at most `25 ε ^ 2`. -/
lemma sum_xx (v : ι ⊕ (ι × α)) : ∑ k with v ∈ R.vb k, R.xx k ≤ 25 * R.ε ^ 2 := by
  rw [sum_filter_ind, Fintype.sum_sum_type]
  simp only [R.mem_vb]
  have e1 : ∑ k, ind (R.inv' (.inr k) v) * R.xx (.inr k) = (∑ k, ind (R.inv' (.inr k) v)) * R.y := by
    rw [sum_mul]; rfl
  have e2 : ∑ k, ind (R.inv' (.inl k) v) * R.xx (.inl k)
      = (∑ k, ind (R.inv' (.inl k) v)) * (2 * (R.ε / R.L) ^ 2) := by rw [sum_mul]; rfl
  rw [e1, e2]
  have y0 := R.y0
  rcases v with r | w
  · have h1 := mul_le_mul_of_nonneg_right (R.count_row r) y0
    have h2 := mul_le_mul_of_nonneg_right (R.count_conf r)
      (by positivity : 0 ≤ 2 * (R.ε / R.L) ^ 2)
    have h3 : 6 * R.D * R.D' * (2 * (R.ε / R.L) ^ 2) ≤ 12 * ((R.ε / R.L) ^ 2 * R.L * R.D) := by
      have : R.D' * ((R.ε / R.L) ^ 2 * R.D) ≤ R.L * ((R.ε / R.L) ^ 2 * R.D) :=
        mul_le_mul_of_nonneg_right R.DL (mul_nonneg (sq_nonneg _) R.D0'.le)
      nlinarith
    linarith [R.εL, R.y_small2]
  · have h1 := mul_le_mul_of_nonneg_right (R.count_coin w) y0
    have h2 : ∑ k, ind (R.inv' (.inl k) (.inr w)) = 0 := by
      refine sum_eq_zero fun k _ => ind_false fun h => ?_
      rcases h.2 with h | h <;> cases h
    rw [h2, zero_mul]
    linarith [R.y_small1, sq_nonneg R.ε]

end Rd
end
end Pointwise
