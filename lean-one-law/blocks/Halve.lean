import Words

/-!
# Halving

Lemma 7.9 of the paper. In each step every alive label stays alive with probability 1/2, and the
local lemma keeps the degrees and the test sums under control. `Good j A` is what is known about the
set `A` of alive labels when `j` steps are left. The numbers are collected in `HS`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

/-- fair coins -/
def coin (I : Type*) [Fintype I] : Sys I Bool :=
  prodSys (fun _ _ => 1 / 2) (fun _ _ => by norm_num) fun _ => by simp

lemma sum_ind {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P] :
    ∑ x, ind (P x) = ((univ.filter P).card : ℝ) := by
  rw [card_filter]; push_cast
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [ind, h]

lemma sum_ind_eq {I : Type*} [Fintype I] (a : I) (f : I → ℝ) : ∑ x, ind (x = a) * f x = f a := by
  rw [sum_eq_single a]
  · rw [ind_true rfl, one_mul]
  · intro b _ h; rw [ind_false h, zero_mul]
  · intro h; exact absurd (mem_univ _) h

lemma coin_Av {I : Type*} [Fintype I] (G : (I → Bool) → ℝ) (v : I) (z : I → Bool) :
    (coin I).Av v G z = 1 / 2 * G (update z v true) + 1 / 2 * G (update z v false) := by
  change ∑ b : Bool, 1 / 2 * G (update z v b) = _
  rw [Fintype.sum_bool]

/-- probability that all coins of a set show heads -/
lemma coin_all {I : Type*} [Fintype I] (T : Finset I) :
    (coin I).E (fun x => ind (∀ p ∈ T, x p = true)) = (1 / 2) ^ T.card := by
  have h1 : ∀ x : I → Bool, ind (∀ p ∈ T, x p = true) = ∏ p ∈ T, ind (x p = true) := fun x => by
    induction T using Finset.induction_on with
    | empty => simp [ind]
    | @insert a T ha ih =>
      rw [prod_insert ha, ← ih, ← ind_and]; exact ind_congr (forall_mem_insert _ _ _)
  simp only [h1]
  rw [← prod_const]
  have h2 : ∀ T : Finset I, (coin I).E (fun x => ∏ p ∈ T, ind (x p = true))
      = ∏ p ∈ T, (1 / 2 : ℝ) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp [(coin I).E_const]
    | @insert a T ha ih =>
      simp only [prod_insert ha]
      rw [(coin I).E_indep (A := {a}) (B := T) (by simpa using ha)
        (F := fun x => ind (x a = true)) (G := fun x => ∏ p ∈ T, ind (x p = true)), ih,
        (coin I).E_row a fun b => ind (b = true)]
      · congr 1
        change ∑ b : Bool, 1 / 2 * ind (b = true) = _
        simp [ind]
      · intro z z' h; beta_reduce; rw [h a (mem_singleton_self a)]
      · intro z z' h; exact prod_congr rfl fun p hp => by rw [h p hp]
  exact h2 T

lemma mixs {X Z : Type*} [Fintype X] [Fintype Z] (Λ : X → ℝ) (Λ' : X → Z → ℝ) (F : Z → ℝ) :
    ∑ z, (∑ x, Λ x * Λ' x z) * F z = ∑ x, Λ x * ∑ z, Λ' x z * F z := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

/-- the data and the numbers for the levels -/
structure HS (R V L ι : Type*) [Fintype R] [Fintype L] [Fintype ι] where
  β : R → V
  X : R × L → R × L → Prop
  symm : ∀ p q, X p q → X q p
  S : Sys R L
  θ : R × L → ℝ
  μ : V → ι → (R → L) → ℝ
  i₀ : ι
  k : ℕ
  (U δ D η : ℝ)
  (g e s₁ s₂ pr : ℕ → ℝ)
  m : ℕ → ℕ
  θ0 : ∀ p, 0 ≤ θ p
  θ1 : ∀ p, θ p ≤ 1
  μ0 : ∀ v i y, 0 ≤ μ v i y
  μU : ∀ v i y, μ v i y ≤ U
  μ1 : ∀ v, μ v i₀ = fun _ => 1
  size : ∀ v, (univ.filter fun r => β r = v).card ≤ k
  δ1 : δ ≤ 1
  D1 : 1 ≤ D
  η0 : 0 ≤ η
  η1 : η ≤ 1
  gΔ : ∀ j, g j ≤ D * 2 ^ j
  ge : ∀ j, 0 ≤ g j - g (j + 1) / 2
  e1 : ∀ j, e j ≤ 1 / 2
  s10 : ∀ j, 0 ≤ s₁ j
  s11 : ∀ j, s₁ j ≤ 1
  s20 : ∀ j, 0 ≤ s₂ j
  s21 : ∀ j, s₂ j * (U / (D * 2 ^ (j + 1))) ≤ 1
  hpr : ∀ j, (2 * (D * 2 ^ (j + 1)) + 1)
      * Real.exp (s₁ j ^ 2 * (D * 2 ^ (j + 1)) - s₁ j * (g j - g (j + 1) / 2))
    + 2 ^ k * ((4 * (D * 2 ^ (j + 1))) ^ k * (Fintype.card ι
      * (2 * Real.exp (s₂ j ^ 2 * (U / (D * 2 ^ (j + 1))) * (U + 1) - s₂ j * (e j - e (j + 1))))))
    ≤ pr j
  m1 : ∀ j, 1 ≤ m j
  hm : ∀ j, 7 * (D * 2 ^ (j + 1)) ≤ m j
  small : ∀ j, 4 * (m j : ℝ) ^ 2 * pr j ≤ 1
  loss : ∀ j, 2 ^ (k + 1) * (k + 1) * (4 * m j * pr j) ≤ η / 2 ^ (j + 1)

namespace HS
variable {R V L ι : Type*} [Fintype R] [Fintype L] [Fintype ι] (H : HS R V L ι)

def Bl (v : V) : Finset R := univ.filter fun r => H.β r = v

/-- mean degree -/
def Δ (j : ℕ) : ℝ := H.D * 2 ^ j

/-- test sum -/
def ts (j : ℕ) (A : Finset (R × L)) (r : R) (C : Finset R) (μ : (R → L) → ℝ) (z : R → L) : ℝ :=
  ∑ t, ind ((r, t) ∈ A) * (1 / (2 * H.Δ j)) * H.S.M (insert r C) μ (update z r t)

structure Good (j : ℕ) (A : Finset (R × L)) : Prop where
  tst : ∀ v i, ∀ r ∈ H.Bl v, ∀ C ⊆ H.Bl v, r ∉ C → ∀ z : R → L, (∀ r' ∈ C, (r', z r') ∈ A) →
    |H.ts j A r C (H.μ v i) z - H.S.M C (H.μ v i) z| ≤ H.e j
  tot : ∀ p ∈ A, ((A.filter fun q => H.X p q).card : ℝ) ≤ H.θ p * H.Δ j + H.g j
  deg : ∀ p ∈ A, ∀ r, ((A.filter fun q => H.X p q ∧ q.1 = r).card : ℝ) ≤ H.δ * H.Δ j + H.g j


/-- labels that stay alive -/
def kp (A : Finset (R × L)) (x : R × L → Bool) : Finset (R × L) := A.filter fun p => x p = true

variable {H}

lemma Δ1 (j : ℕ) : 1 ≤ H.Δ j := one_le_mul_of_one_le_of_one_le H.D1 (one_le_pow₀ one_le_two)
lemma Δ_succ (j : ℕ) : H.Δ (j + 1) = 2 * H.Δ j := by unfold Δ; rw [pow_succ]; ring

lemma U1 (v : V) (y : R → L) : 1 ≤ H.U := by
  have := H.μU v H.i₀ y; rwa [H.μ1] at this

/-- number of heads in a set -/
lemma cnt_pr (j : ℕ) (N : Finset (R × L)) (hN : (N.card : ℝ) ≤ 2 * H.Δ (j + 1)) :
    (coin (R × L)).Pr (fun x => (N.card : ℝ) / 2 + (H.g j - H.g (j + 1) / 2)
        < (N.filter fun p => x p = true).card)
      ≤ Real.exp (H.s₁ j ^ 2 * H.Δ (j + 1) - H.s₁ j * (H.g j - H.g (j + 1) / 2)) := by
  let G : R × L → (R × L → Bool) → ℝ := fun p x => ind (p ∈ N ∧ x p = true)
  let g : R × L → ℝ := fun p => ind (p ∈ N) * (1 / 2)
  have hg : ∑ p, g p = N.card / 2 := by
    rw [← sum_mul]
    have : ∑ p, ind (p ∈ N) = N.card := by
      rw [sum_ind]; congr 2; ext; simp
    rw [this]; ring
  have h := (coin (R × L)).tail_seq (fun p => (Fintype.equivFin (R × L) p).val)
    (Fin.val_injective.comp (Fintype.equivFin _).injective) ⟨fun _ => true⟩ (G := G) (g := g)
    (s := 1) (t := H.s₁ j) (u := H.g j - H.g (j + 1) / 2) (fun _ _ => ind_nonneg _)
    (fun _ _ => ind_le_one _) (fun v x x' hx => ?_) (fun v z => ?_) (H.s10 j)
    (by rw [mul_one]; exact H.s11 j)
  · rw [hg] at h
    refine le_trans (le_of_eq ?_) (h.trans (Real.exp_le_exp.2 (sub_le_sub_right ?_ _)))
    · congr 1; funext x
      have : ∑ v, G v x = (N.filter fun p => x p = true).card := by
        simp only [G]
        rw [sum_ind]; congr 2; ext p; simp
      rw [this]
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · have := hx v (mem_filter.2 ⟨mem_univ _, le_rfl⟩)
    simp only [G, this]
  · rw [coin_Av]
    simp only [G, update_self, g]
    by_cases hv : v ∈ N <;> simp [ind, hv]

/-- a weighted number of heads in a row -/
lemma row_pr (j : ℕ) (U1 : 1 ≤ H.U) (r : R) {a : L → ℝ} (a0 : ∀ t, 0 ≤ a t)
    (a1 : ∀ t, a t ≤ H.U / (2 * H.Δ (j + 1))) (a2 : ∑ t, a t ≤ H.U + 1) (b : Bool) :
    (coin (R × L)).Pr (fun x => ∑ t, a t + (H.e j - H.e (j + 1)) < ∑ t, 2 * ind (x (r, t) = b) * a t)
      ≤ Real.exp (H.s₂ j ^ 2 * (H.U / H.Δ (j + 1)) * (H.U + 1)
        - H.s₂ j * (H.e j - H.e (j + 1))) := by
  have hΔ := Δ1 (H := H) (j + 1)
  let G : R × L → (R × L → Bool) → ℝ := fun p x => ind (p.1 = r) * (2 * ind (x p = b) * a p.2)
  let g : R × L → ℝ := fun p => ind (p.1 = r) * a p.2
  have row : ∀ f : R × L → ℝ, ∑ p : R × L, ind (p.1 = r) * f p = ∑ t, f (r, t) := fun f => by
    rw [Fintype.sum_prod_type, sum_eq_single r]
    · exact sum_congr rfl fun t _ => by rw [ind_true rfl, one_mul]
    · intro r' _ h; exact sum_eq_zero fun t _ => by rw [ind_false h, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have e2 : 2 * (H.U / (2 * H.Δ (j + 1))) = H.U / H.Δ (j + 1) := by field_simp
  have G0 : ∀ p x, 0 ≤ G p x := fun p x =>
    mul_nonneg (ind_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (ind_nonneg _)) (a0 _))
  have h := (coin (R × L)).tail_seq (fun p => (Fintype.equivFin (R × L) p).val)
    (Fin.val_injective.comp (Fintype.equivFin _).injective) ⟨fun _ => true⟩ (G := G) (g := g)
    (s := H.U / H.Δ (j + 1)) (t := H.s₂ j) (u := H.e j - H.e (j + 1)) G0
    (fun p x => ?_) (fun v x x' hx => ?_) (fun v z => ?_) (H.s20 j) (H.s21 j)
  · have h1 : ∑ p, g p = ∑ t, a t := row fun p => a p.2
    have h2 : ∀ x, ∑ p, G p x = ∑ t, 2 * ind (x (r, t) = b) * a t := fun x =>
      row fun p => 2 * ind (x p = b) * a p.2
    simp only [h1, h2] at h
    refine h.trans (Real.exp_le_exp.2 (sub_le_sub_right ?_ _))
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  · rw [← e2]
    refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg zero_le_two (ind_nonneg _)) (a0 _))
      (ind_le_one _)).trans ?_
    refine mul_le_mul ?_ (a1 _) (a0 _) zero_le_two
    linarith [ind_le_one (x p = b)]
  · have := hx v (mem_filter.2 ⟨mem_univ _, le_rfl⟩)
    simp only [G, this]
  · rw [coin_Av]
    simp only [G, update_self, g]
    cases b <;> simp [ind]

variable (H) in
/-- the bad event of a label -/
def bad (j : ℕ) (A : Finset (R × L)) (p : R × L) (x : R × L → Bool) : Prop :=
  p ∈ A ∧ (
    ((A.filter fun q => H.X p q).card : ℝ) / 2 + (H.g j - H.g (j + 1) / 2)
        < ((A.filter fun q => H.X p q).filter fun q => x q = true).card ∨
    (∃ r, ((A.filter fun q => H.X p q ∧ q.1 = r).card : ℝ) / 2 + (H.g j - H.g (j + 1) / 2)
        < ((A.filter fun q => H.X p q ∧ q.1 = r).filter fun q => x q = true).card) ∨
    ∃ C ⊆ H.Bl (H.β p.1), p.1 ∉ C ∧ ∃ z : R → L, (∀ r ∈ C, (r, z r) ∈ A) ∧ ∃ i,
      H.e j - H.e (j + 1) < |H.ts j (kp A x) p.1 C (H.μ (H.β p.1) i) z
        - H.ts (j + 1) A p.1 C (H.μ (H.β p.1) i) z|)

/-- the coins that a bad event depends on -/
def nh (H : HS R V L ι) (A : Finset (R × L)) (p : R × L) : Finset (R × L) :=
  univ.filter fun q => q = p ∨ p ∈ A ∧ q ∈ A ∧ (q.1 = p.1 ∨ H.X p q)

lemma nh_symm {A : Finset (R × L)} {p q : R × L} (h : p ∈ H.nh A q) : q ∈ H.nh A p := by
  rcases (mem_filter.1 h).2 with h | ⟨h1, h2, h3⟩
  · exact mem_filter.2 ⟨mem_univ _, Or.inl h.symm⟩
  · refine mem_filter.2 ⟨mem_univ _, Or.inr ⟨h2, h1, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3.symm
    · exact Or.inr (H.symm _ _ h3)

lemma ts_kp (j : ℕ) (A : Finset (R × L)) (x : R × L → Bool) (r : R) (C : Finset R)
    (μ : (R → L) → ℝ) (z : R → L) : H.ts j (kp A x) r C μ z = ∑ t, 2 * ind (x (r, t) = true)
      * (ind ((r, t) ∈ A) * (1 / (2 * H.Δ (j + 1))) * H.S.M (insert r C) μ (update z r t)) := by
  have hΔ := Δ1 (H := H) j
  refine sum_congr rfl fun t _ => ?_
  have h1 : ind ((r, t) ∈ kp A x) = ind ((r, t) ∈ A) * ind (x (r, t) = true) := by
    rw [← ind_and]; exact ind_congr mem_filter
  rw [h1, Δ_succ]
  field_simp

lemma ts_congr (j : ℕ) (A : Finset (R × L)) (r : R) (C : Finset R)
    (μ : (R → L) → ℝ) {z z' : R → L} (h : ∀ r ∈ C, z r = z' r) :
    H.ts j A r C μ z = H.ts j A r C μ z' := by
  unfold ts
  refine sum_congr rfl fun t _ => ?_
  rw [H.S.M_congr _ _ fun r' hr' => ?_]
  by_cases h' : r' = r
  · rw [h', update_self, update_self]
  · rw [update_of_ne h', update_of_ne h', h r' ((mem_insert.1 hr').resolve_left h')]

lemma bad_dep (j : ℕ) (A : Finset (R × L)) (p : R × L) :
    Dep (H.nh A p) fun x => ind (H.bad j A p x) := by
  intro x x' h
  refine ind_congr (and_congr_right fun hp => ?_)
  have h1 : ∀ q ∈ A, H.X p q → x q = x' q := fun q hq hX =>
    h q (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hp, hq, Or.inr hX⟩⟩)
  have h2 : ∀ t, (p.1, t) ∈ A → x (p.1, t) = x' (p.1, t) := fun t ht =>
    h _ (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hp, ht, Or.inl rfl⟩⟩)
  have e1 : (A.filter fun q => H.X p q).filter (fun q => x q = true)
      = (A.filter fun q => H.X p q).filter fun q => x' q = true :=
    filter_congr fun q hq => by rw [h1 q (mem_filter.1 hq).1 (mem_filter.1 hq).2]
  have e2 : ∀ r, (A.filter fun q => H.X p q ∧ q.1 = r).filter (fun q => x q = true)
      = (A.filter fun q => H.X p q ∧ q.1 = r).filter fun q => x' q = true := fun r =>
    filter_congr fun q hq => by rw [h1 q (mem_filter.1 hq).1 (mem_filter.1 hq).2.1]
  have e3 : ∀ C μ z, H.ts j (kp A x) p.1 C μ z = H.ts j (kp A x') p.1 C μ z := fun C μ z => by
    rw [ts_kp, ts_kp]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : (p.1, t) ∈ A
    · rw [h2 t ht]
    · rw [ind_false ht]; ring
  simp only [e1, e2, e3]

namespace Good
variable {j : ℕ} {A : Finset (R × L)}

lemma tot2 (G : H.Good j A) {p : R × L} (hp : p ∈ A) :
    ((A.filter fun q => H.X p q).card : ℝ) ≤ 2 * H.Δ j := by
  have h1 := G.tot p hp
  have h2 := mul_le_mul_of_nonneg_right (H.θ1 p) (zero_le_one.trans (Δ1 (H := H) j))
  have h3 : H.g j ≤ H.Δ j := H.gΔ j
  linarith

lemma row (G : H.Good j A) (r : R) (w : R → L) :
    1 / 2 ≤ ((univ.filter fun t => (r, t) ∈ A).card : ℝ) / (2 * H.Δ j) ∧
    ((univ.filter fun t => (r, t) ∈ A).card : ℝ) / (2 * H.Δ j) ≤ 3 / 2 := by
  have h := G.tst (H.β r) H.i₀ r (mem_filter.2 ⟨mem_univ _, rfl⟩) ∅ (empty_subset _)
    (notMem_empty _) w fun _ h => absurd h (notMem_empty _)
  rw [H.μ1] at h
  unfold ts at h
  simp only [M_const, mul_one] at h
  rw [← sum_mul] at h
  have e : ∑ t, ind ((r, t) ∈ A) = (univ.filter fun t => (r, t) ∈ A).card := sum_ind _
  rw [e, mul_one_div] at h
  have h1 := abs_le.1 h
  have h2 := H.e1 j
  constructor <;> linarith

lemma row_card (G : H.Good j A) (r : R) :
    ((univ.filter fun t => (r, t) ∈ A).card : ℝ) ≤ 4 * H.Δ j := by
  have hΔ := Δ1 (H := H) j
  by_cases hw : Nonempty (R → L)
  · have h := (G.row r (Classical.choice hw)).2
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  · have h1 := H.S.wt_sum
    rw [not_nonempty_iff] at hw
    simp at h1

lemma nh_card (G : H.Good j A) (p : R × L) : ((H.nh A p).card : ℝ) ≤ 7 * H.Δ j := by
  have hΔ := Δ1 (H := H) j
  by_cases hp : p ∈ A
  · have hsub : H.nh A p ⊆ ({p} ∪ (univ.filter fun t => (p.1, t) ∈ A).image fun t => (p.1, t))
        ∪ A.filter fun q => H.X p q := by
      intro q hq
      rcases (mem_filter.1 hq).2 with h | ⟨h1, h2, h3 | h3⟩
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.2 h))
      · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨q.2, ?_, ?_⟩))
        · rw [← h3]; exact mem_filter.2 ⟨mem_univ _, h2⟩
        · rw [← h3]
      · exact mem_union_right _ (mem_filter.2 ⟨h2, h3⟩)
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
    rw [card_singleton] at h1
    have h2 : ((H.nh A p).card : ℝ) ≤ 1 + (univ.filter fun t => (p.1, t) ∈ A).card
        + (A.filter fun q => H.X p q).card := by exact_mod_cast h1
    linarith [G.row_card p.1, G.tot2 hp]
  · have : H.nh A p = {p} := by
      ext q; simp [nh, hp]
    rw [this, card_singleton]; push_cast; linarith

/-- the bad event of a label is rare -/
lemma bad_pr (G : H.Good (j + 1) A) (p : R × L) : (coin (R × L)).Pr (H.bad j A p) ≤ H.pr j := by
  have hΔ := Δ1 (H := H) (j + 1)
  have hΔ0 : 0 ≤ H.Δ (j + 1) := by linarith
  set Q := coin (R × L)
  obtain ⟨w⟩ : Nonempty (R → L) := by
    by_contra h'
    have h1 := H.S.wt_sum
    rw [not_nonempty_iff] at h'
    simp at h1
  have U1 := U1 (H := H) (H.β p.1) w
  set X1 := Real.exp (H.s₁ j ^ 2 * H.Δ (j + 1) - H.s₁ j * (H.g j - H.g (j + 1) / 2)) with hX1
  set X2 := Real.exp (H.s₂ j ^ 2 * (H.U / H.Δ (j + 1)) * (H.U + 1)
        - H.s₂ j * (H.e j - H.e (j + 1))) with hX2
  have X10 : 0 < X1 := Real.exp_pos _
  have X20 : 0 < X2 := Real.exp_pos _
  have hpr : (2 * H.Δ (j + 1) + 1) * X1
    + 2 ^ H.k * ((4 * H.Δ (j + 1)) ^ H.k * (Fintype.card ι * (2 * X2))) ≤ H.pr j := H.hpr j
  by_cases hp : p ∈ A
  swap
  · have : Q.Pr (H.bad j A p) ≤ 0 := Q.E_le_of fun x => (ind_false fun h => hp h.1).le
    refine this.trans (le_trans ?_ hpr); positivity
  have hB : ((H.Bl (H.β p.1)).card : ℝ) ≤ H.k := by exact_mod_cast H.size _
  -- words
  let Z : Finset R → Finset (R → L) := fun B =>
    Fintype.piFinset fun r => if r ∈ B then univ.filter (fun t => (r, t) ∈ A) else {w r}
  have hD : 1 ≤ 4 * H.Δ (j + 1) := by linarith
  have Z1 : ∀ B ⊆ H.Bl (H.β p.1), ((Z B).card : ℝ) ≤ (4 * H.Δ (j + 1)) ^ H.k := fun B hB => by
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ r, (((if r ∈ B then univ.filter (fun t => (r, t) ∈ A) else {w r} : Finset L)).card : ℝ)
        = ∏ r ∈ B, ((univ.filter (fun t => (r, t) ∈ A)).card : ℝ) := by
          rw [← prod_subset (subset_univ B) fun r _ hr => by simp [hr]]
          exact prod_congr rfl fun r hr => by simp [hr]
      _ ≤ ∏ _r ∈ B, 4 * H.Δ (j + 1) :=
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun r _ => G.row_card r
      _ = (4 * H.Δ (j + 1)) ^ B.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hD ((card_le_card hB).trans (H.size _))
  have Z2 : ∀ B z, (∀ r ∈ B, (r, z r) ∈ A) → B.piecewise z w ∈ Z B := fun B z hz => by
    rw [Fintype.mem_piFinset]
    intro r
    by_cases h : r ∈ B
    · rw [ite_eq_left h, piecewise_eq_of_mem _ _ _ h]
      exact mem_filter.2 ⟨mem_univ _, hz r h⟩
    · rw [ite_eq_right h, piecewise_eq_of_notMem _ _ _ h]; exact mem_singleton_self _
  -- one test
  have E3 : ∀ C z i, (∀ r ∈ C, (r, z r) ∈ A) → C ⊆ H.Bl (H.β p.1) → p.1 ∉ C →
      Q.Pr (fun x => H.e j - H.e (j + 1) < |H.ts j (kp A x) p.1 C (H.μ (H.β p.1) i) z
        - H.ts (j + 1) A p.1 C (H.μ (H.β p.1) i) z|) ≤ 2 * X2 := by
    intro C z i hz hC hpC
    let a : L → ℝ := fun t => ind ((p.1, t) ∈ A) * (1 / (2 * H.Δ (j + 1)))
      * H.S.M (insert p.1 C) (H.μ (H.β p.1) i) (update z p.1 t)
    have M0 : ∀ B y, 0 ≤ H.S.M B (H.μ (H.β p.1) i) y := fun B y => H.S.M_nonneg (H.μ0 _ i) _ _
    have M1 : ∀ B y, H.S.M B (H.μ (H.β p.1) i) y ≤ H.U := fun B y => H.S.E_le_of fun y => H.μU _ i _
    have b0 : 0 ≤ 1 / (2 * H.Δ (j + 1)) := by positivity
    have a0 : ∀ t, 0 ≤ a t := fun t => mul_nonneg (mul_nonneg (ind_nonneg _) b0) (M0 _ _)
    have a1 : ∀ t, a t ≤ H.U / (2 * H.Δ (j + 1)) := fun t => by
      have h1 := mul_le_mul (mul_le_of_le_one_left b0 (ind_le_one ((p.1, t) ∈ A)))
        (M1 (insert p.1 C) (update z p.1 t)) (M0 _ _) b0
      refine h1.trans (le_of_eq (by ring))
    have a2 : ∑ t, a t ≤ H.U + 1 := by
      have h1 := (abs_le.1 (G.tst (H.β p.1) i p.1 (mem_filter.2 ⟨mem_univ _, rfl⟩) C hC hpC z hz)).2
      have h2 := M1 C z
      have h3 := H.e1 (j + 1)
      change ∑ t, a t - _ ≤ _ at h1
      linarith
    have p1 := row_pr (H := H) j U1 p.1 a0 a1 a2 true
    have p2 := row_pr (H := H) j U1 p.1 a0 a1 a2 false
    refine (Q.Pr_mono (B' := fun x => ∑ t, a t + (H.e j - H.e (j + 1))
        < ∑ t, 2 * ind (x (p.1, t) = true) * a t ∨ ∑ t, a t + (H.e j - H.e (j + 1))
        < ∑ t, 2 * ind (x (p.1, t) = false) * a t) fun x hx => ?_).trans ((Q.Pr_or _ _).trans ?_)
    · rw [ts_kp] at hx
      change _ < |∑ t, 2 * ind (x (p.1, t) = true) * a t - ∑ t, a t| at hx
      have e : ∑ t, 2 * ind (x (p.1, t) = false) * a t
          = 2 * ∑ t, a t - ∑ t, 2 * ind (x (p.1, t) = true) * a t := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun t _ => ?_
        cases x (p.1, t) <;> simp [ind]
      rcases lt_abs.1 hx with h | h
      · left; linarith
      · right; rw [e]; linarith
    · linarith
  have E1 : Q.Pr (fun x => ((A.filter fun q => H.X p q).card : ℝ) / 2 + (H.g j - H.g (j + 1) / 2)
        < ((A.filter fun q => H.X p q).filter fun q => x q = true).card) ≤ X1 :=
    cnt_pr j _ (G.tot2 hp)
  have E2 : Q.Pr (fun x => ∃ r, ((A.filter fun q => H.X p q ∧ q.1 = r).card : ℝ) / 2
        + (H.g j - H.g (j + 1) / 2)
        < ((A.filter fun q => H.X p q ∧ q.1 = r).filter fun q => x q = true).card)
      ≤ 2 * H.Δ (j + 1) * X1 := by
    refine (Q.Pr_mono (B' := fun x => ∃ r ∈ (A.filter fun q => H.X p q).image Prod.fst,
      ((A.filter fun q => H.X p q ∧ q.1 = r).card : ℝ) / 2 + (H.g j - H.g (j + 1) / 2)
        < ((A.filter fun q => H.X p q ∧ q.1 = r).filter fun q => x q = true).card)
        fun x hx => ?_).trans ((Q.Pr_exists_le _ _ (c := X1) fun r hr => ?_).trans
          (mul_le_mul_of_nonneg_right ?_ X10.le))
    · obtain ⟨r, hr⟩ := hx
      refine ⟨r, ?_, hr⟩
      have h1 := H.ge j
      have h2 : (0 : ℝ) < ((A.filter fun q => H.X p q ∧ q.1 = r).filter fun q => x q = true).card :=
        lt_of_le_of_lt (by positivity) hr
      obtain ⟨q, hq⟩ := card_pos.1 (Nat.cast_pos.1 h2)
      have h3 := mem_filter.1 (mem_filter.1 hq).1
      exact mem_image.2 ⟨q, mem_filter.2 ⟨h3.1, h3.2.1⟩, h3.2.2⟩
    · refine cnt_pr j _ (le_trans ?_ (G.tot2 hp))
      have : (A.filter fun q => H.X p q ∧ q.1 = r) ⊆ A.filter fun q => H.X p q := fun q hq => by
        have h := mem_filter.1 hq
        exact mem_filter.2 ⟨h.1, h.2.1⟩
      exact_mod_cast card_le_card this
    · exact le_trans (by exact_mod_cast card_image_le) (G.tot2 hp)
  have E4 : Q.Pr (fun x => ∃ C ⊆ H.Bl (H.β p.1), p.1 ∉ C ∧ ∃ z : R → L, (∀ r ∈ C, (r, z r) ∈ A) ∧
      ∃ i, H.e j - H.e (j + 1) < |H.ts j (kp A x) p.1 C (H.μ (H.β p.1) i) z
        - H.ts (j + 1) A p.1 C (H.μ (H.β p.1) i) z|)
      ≤ 2 ^ H.k * ((4 * H.Δ (j + 1)) ^ H.k * (Fintype.card ι * (2 * X2))) := by
    refine (Q.Pr_mono (B' := fun x => ∃ C ∈ (H.Bl (H.β p.1)).powerset.filter (fun C => p.1 ∉ C),
      ∃ z ∈ Z C, ∃ i ∈ (univ : Finset ι),
        H.e j - H.e (j + 1) < |H.ts j (kp A x) p.1 C (H.μ (H.β p.1) i) z
          - H.ts (j + 1) A p.1 C (H.μ (H.β p.1) i) z|) ?_).trans ?_
    · rintro x ⟨C, h1, h2, z, h3, i, h4⟩
      refine ⟨C, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩, _, Z2 C z h3, i, mem_univ _, ?_⟩
      have h7 : ∀ r' ∈ C, C.piecewise z w r' = z r' := fun r' hr' => piecewise_eq_of_mem _ _ _ hr'
      rwa [ts_congr _ _ _ _ _ h7, ts_congr _ _ _ _ _ h7]
    · refine (Q.Pr_exists_le _ _ (c := (4 * H.Δ (j + 1)) ^ H.k * (Fintype.card ι * (2 * X2)))
        fun C hC => ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · have hC1 := mem_powerset.1 (mem_filter.1 hC).1
        have hC2 := (mem_filter.1 hC).2
        refine (Q.Pr_exists_le _ _ (c := Fintype.card ι * (2 * X2)) fun z hz => ?_).trans
          (mul_le_mul_of_nonneg_right (Z1 C hC1) (by positivity))
        refine (Q.Pr_exists_le _ _ (c := 2 * X2) fun i _ => E3 C z i (fun r hr => ?_) hC1 hC2).trans
          (by rw [card_univ])
        have := (Fintype.mem_piFinset.1 hz) r
        rw [ite_eq_left hr] at this
        exact (mem_filter.1 this).2
      · have h1 : ((H.Bl (H.β p.1)).powerset.filter (fun C => p.1 ∉ C)).card ≤ 2 ^ H.k :=
          (card_le_card (filter_subset _ _)).trans (by
            rw [card_powerset]; exact Nat.pow_le_pow_right two_pos (H.size _))
        exact_mod_cast h1
  refine (Q.Pr_mono (fun x hx => hx.2)).trans ((Q.Pr_or _ _).trans (le_trans
    (add_le_add E1 ((Q.Pr_or _ _).trans (add_le_add E2 E4))) (le_trans (le_of_eq ?_) hpr)))
  ring

/-- one step, no bad event -/
lemma next (G : H.Good (j + 1) A) {x : R × L → Bool} (hx : ∀ p, ¬ H.bad j A p x) :
    H.Good j (kp A x) := by
  have hf : ∀ (P : R × L → Prop) [DecidablePred P], (kp A x).filter P = (A.filter P).filter fun q => x q = true :=
    fun P _ => by unfold kp; rw [filter_comm]
  refine ⟨fun v i r hr C hC hrC z hz => ?_, fun p hp => ?_, fun p hp r => ?_⟩
  · have hz' : ∀ r' ∈ C, (r', z r') ∈ A := fun r' hr' => (mem_filter.1 (hz r' hr')).1
    obtain ⟨t, ht⟩ : (univ.filter fun t => (r, t) ∈ A).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := (G.row r z).1
      rw [h, card_empty] at this
      norm_num at this
    have hv : H.β r = v := (mem_filter.1 hr).2
    subst hv
    have h1 := G.tst _ i r hr C hC hrC z hz'
    have h2 : ¬ H.e j - H.e (j + 1) < |H.ts j (kp A x) r C (H.μ (H.β r) i) z
        - H.ts (j + 1) A r C (H.μ (H.β r) i) z| := fun h =>
      hx (r, t) ⟨(mem_filter.1 ht).2, Or.inr (Or.inr ⟨C, hC, hrC, z, hz', i, h⟩)⟩
    have h3 := abs_add_le (H.ts j (kp A x) r C (H.μ (H.β r) i) z
        - H.ts (j + 1) A r C (H.μ (H.β r) i) z)
      (H.ts (j + 1) A r C (H.μ (H.β r) i) z - H.S.M C (H.μ (H.β r) i) z)
    rw [sub_add_sub_cancel] at h3
    linarith [not_lt.1 h2]
  · have hp' := (mem_filter.1 hp).1
    have h1 := G.tot p hp'
    have h2 := not_lt.1 fun h => hx p ⟨hp', Or.inl h⟩
    rw [hf]
    rw [Δ_succ] at h1
    linarith
  · have hp' := (mem_filter.1 hp).1
    have h1 := G.deg p hp' r
    have h2 := not_lt.1 fun h => hx p ⟨hp', Or.inr (Or.inl ⟨r, h⟩)⟩
    rw [hf]
    rw [Δ_succ] at h1
    linarith

end Good

lemma lin_mul {ι : Type*} [Fintype ι] (Λ a : ι → ℝ) (K : ℝ) :
    ∑ x, Λ x * (a x * K) = (∑ x, Λ x * a x) * K := by
  rw [sum_mul]; exact sum_congr rfl fun x _ => by ring

lemma step_num {y η h : ℝ} {k : ℕ} (y0 : 0 ≤ y) (hη2 : η * h ≤ 1 / 2)
    (ly : 2 ^ (k + 1) * (k + 1) * y ≤ η * h) :
    1 + y ≤ Real.exp (η * h) ∧ 2 ^ k * ((1 + y) ^ k - 1) ≤ η * h := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have p2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  have y1 : (k + 1) * y ≤ η * h := by
    refine le_trans ?_ ly
    have := mul_le_mul_of_nonneg_right p2 (by positivity : 0 ≤ (k + 1) * y)
    linarith
  have hky : 0 ≤ k * y := by positivity
  constructor
  · refine (add_comm (1 : ℝ) y).le.trans ((Real.add_one_le_exp y).trans (Real.exp_le_exp.2 ?_))
    linarith
  · have Q2 : (1 + y) ^ k ≤ 1 + 2 * (k * y) := by
      have a1 : (1 + y) ^ k ≤ Real.exp (k * y) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) _
      have a2 : k * y ≤ 1 := by linarith
      have a3 := exp_le_quad (y := k * y) (by rwa [abs_of_nonneg hky])
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 Q2) (by positivity)) ?_
    refine le_trans ?_ ly
    rw [pow_succ]
    have : (0 : ℝ) ≤ 2 ^ k * y := by positivity
    nlinarith

lemma low_num {y x z : ℝ} {n k : ℕ} (y0 : 0 ≤ y) (hk : n ≤ k)
    (Q3 : 2 ^ k * ((1 + y) ^ k - 1) ≤ x) (z0 : 0 ≤ z) (x0 : 0 ≤ x) {S P : ℝ} (P0 : 0 ≤ P)
    (z1 : z ≤ 1) (hS : (1 / 2) ^ n - ((1 + y) ^ n - 1) ≤ S) :
    (1 - (x + z)) * (P * (1 / 2) ^ n) ≤ S * ((1 - z) * P) := by
  have q1 : (1 + y) ^ n - 1 ≤ (1 / 2) ^ n * x := by
    have b1 : (1 + y) ^ n ≤ (1 + y) ^ k := pow_le_pow_right₀ (by linarith) hk
    have b2 : (1 : ℝ) ≤ (1 / 2) ^ n * 2 ^ k := by
      have : (1 : ℝ) = (1 / 2) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      calc (1 : ℝ) = (1 / 2) ^ n * 2 ^ n := this
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hk) (by positivity)
    have b3 : 0 ≤ (1 + y) ^ k - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have b4 := mul_le_mul_of_nonneg_right b2 b3
    have b5 := mul_le_mul_of_nonneg_left Q3 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
    linarith
  have s4 : (1 / 2) ^ n * (1 - x) ≤ S := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right s4 (mul_nonneg (sub_nonneg.2 z1) P0))
  have c1 : 1 - (x + z) ≤ (1 - x) * (1 - z) := by nlinarith [mul_nonneg x0 z0]
  have := mul_le_mul_of_nonneg_right c1 (by positivity : (0 : ℝ) ≤ P * (1 / 2) ^ n)
  linarith

/-- **Halving.** -/
theorem halve : ∀ (j : ℕ) (A : Finset (R × L)), H.Good j A → ∃ Λ : Finset (R × L) → ℝ,
    (∀ B, 0 ≤ Λ B) ∧ ∑ B, Λ B = 1 ∧ (∀ B, Λ B ≠ 0 → H.Good 0 B ∧ B ⊆ A) ∧
    (∀ T : Finset (R × L), ∑ B, Λ B * ind (T ⊆ B)
      ≤ Real.exp (H.η * (1 - 1 / 2 ^ j)) ^ T.card * (1 / 2 ^ j) ^ T.card) ∧
    ∀ T ⊆ A, T.card ≤ H.k →
      (1 - H.η * (1 - 1 / 2 ^ j)) * (1 / 2 ^ j) ^ T.card ≤ ∑ B, Λ B * ind (T ⊆ B) := by
  intro j
  induction j with
  | zero =>
    intro A G
    have h1 := sum_ind_eq A fun _ => 1
    simp only [mul_one] at h1
    refine ⟨fun B => ind (B = A), fun _ => ind_nonneg _, h1, fun B hB => ?_, fun T => ?_,
      fun T hT _ => ?_⟩
    · have : B = A := by by_contra h; exact hB (ind_false h)
      rw [this]; exact ⟨G, Subset.refl _⟩
    · rw [sum_ind_eq A fun B => ind (T ⊆ B)]
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp
    · rw [sum_ind_eq A fun B => ind (T ⊆ B), ind_true hT]
      simp
  | succ j ih =>
    intro A G
    have hη := H.η0
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h2j' : (1 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j / 2 := by rw [pow_succ]; field_simp
    have h2j1 : (1 : ℝ) / 2 ^ j ≤ 1 := by
      rw [div_le_one h2j]; exact one_le_pow₀ one_le_two
    have h2j0 : (0 : ℝ) < 1 / 2 ^ j := by positivity
    have hnh : ∀ p, (H.nh A p).card ≤ H.m j := fun p => by
      have h1 : ((H.nh A p).card : ℝ) ≤ H.m j := (G.nh_card p).trans (H.hm j)
      exact_mod_cast h1
    have hp0 : 0 ≤ H.pr j := by
      by_cases hRL : Nonempty (R × L)
      · exact ((coin (R × L)).Pr_nonneg _).trans (G.bad_pr (Classical.choice hRL))
      · refine le_trans ?_ (H.hpr j)
        have hD := H.D1
        have := Real.exp_pos (H.s₁ j ^ 2 * (H.D * 2 ^ (j + 1)) - H.s₁ j * (H.g j - H.g (j + 1) / 2))
        have := Real.exp_pos (H.s₂ j ^ 2 * (H.U / (H.D * 2 ^ (j + 1))) * (H.U + 1)
          - H.s₂ j * (H.e j - H.e (j + 1)))
        positivity
    obtain ⟨Λ, h0, h1, h2, h3⟩ := (coin (R × L)).rare_law (H.bad j A) (H.nh A) (H.m1 j)
      (fun u v h => nh_symm h) hnh (bad_dep j A) hp0 G.bad_pr (H.small j)
    set y := 4 * (H.m j : ℝ) * H.pr j with hy
    have y0 : 0 ≤ y := by positivity
    have ly := H.loss j
    rw [← hy, ← mul_one_div, h2j'] at ly
    have hη2 : H.η * (1 / 2 ^ j / 2) ≤ 1 / 2 := by
      have := mul_le_mul H.η1 h2j1 h2j0.le zero_le_one
      linarith
    obtain ⟨Q1, Q3⟩ := step_num y0 hη2 ly
    have hc : ∀ x, ∃ Λ' : Finset (R × L) → ℝ, (∀ B, 0 ≤ Λ' B) ∧ (Λ x ≠ 0 → ∑ B, Λ' B = 1 ∧
        (∀ B, Λ' B ≠ 0 → H.Good 0 B ∧ B ⊆ kp A x) ∧
        (∀ T : Finset (R × L), ∑ B, Λ' B * ind (T ⊆ B)
          ≤ Real.exp (H.η * (1 - 1 / 2 ^ j)) ^ T.card * (1 / 2 ^ j) ^ T.card) ∧
        (∀ T ⊆ kp A x, T.card ≤ H.k →
          (1 - H.η * (1 - 1 / 2 ^ j)) * (1 / 2 ^ j) ^ T.card ≤ ∑ B, Λ' B * ind (T ⊆ B))) :=
      fun x => by
        by_cases hx : Λ x = 0
        · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => absurd hx h⟩
        · obtain ⟨Λ', a0, a1⟩ := ih _ (G.next (h2 x hx).1)
          exact ⟨Λ', a0, fun _ => a1⟩
    choose Λ' hn hr using hc
    have hsup : ∀ z, ∑ x, Λ x * Λ' x z ≠ 0 → ∃ x, Λ x ≠ 0 ∧ Λ' x z ≠ 0 := fun z hz => by
      obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
    refine ⟨fun B => ∑ x, Λ x * Λ' x B, fun B => ?_, ?_, fun B hB => ?_, fun T => ?_,
      fun T hT hk => ?_⟩
    · exact sum_nonneg fun x _ => mul_nonneg (h0 x) (hn x B)
    · have := mixs Λ Λ' fun _ => 1
      simp only [mul_one] at this
      rw [this, ← h1]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul]
      · rw [(hr x hx).1, mul_one]
    · obtain ⟨x, hx, hB'⟩ := hsup B hB
      have := (hr x hx).2.1 B hB'
      exact ⟨this.1, this.2.trans (filter_subset _ _)⟩
    · rw [mixs Λ Λ' fun B => ind (T ⊆ B)]
      set K := Real.exp (H.η * (1 - 1 / 2 ^ j)) ^ T.card * (1 / 2 ^ j) ^ T.card with hK
      have K0 : 0 ≤ K := by positivity
      have s1 : ∑ x, Λ x * ∑ B, Λ' x B * ind (T ⊆ B)
          ≤ ∑ x, Λ x * (ind (∀ p ∈ T, x p = true) * K) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : Λ x = 0
        · rw [hx, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (h0 x)
        by_cases hT : ∀ p ∈ T, x p = true
        · rw [ind_true hT, one_mul]; exact (hr x hx).2.2.1 T
        · rw [ind_false hT, zero_mul]
          refine le_of_eq (sum_eq_zero fun B _ => ?_)
          by_cases hB : Λ' x B = 0
          · rw [hB, zero_mul]
          · rw [ind_false, mul_zero]
            intro h
            exact hT fun p hp => (mem_filter.1 (((hr x hx).2.1 B hB).2 (h hp))).2
      have s2 := h3 T (fun x => ind (∀ p ∈ T, x p = true)) (fun _ => ind_nonneg _)
        fun x x' h => ind_congr (forall_congr' fun p => forall_congr' fun hp => by rw [h p hp])
      rw [coin_all] at s2
      have s3 := lin_mul Λ (fun x => ind (∀ p ∈ T, x p = true)) K
      have q0 : 0 ≤ 1 + y := by linarith
      have s4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q0 Q1 T.card)
        (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T.card)
      refine s1.trans (s3.le.trans ((mul_le_mul_of_nonneg_right (s2.trans s4) K0).trans
        (le_of_eq ?_)))
      rw [hK, h2j']
      have e1 : Real.exp (H.η * (1 - 1 / 2 ^ j / 2))
          = Real.exp (H.η * (1 / 2 ^ j / 2)) * Real.exp (H.η * (1 - 1 / 2 ^ j)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, mul_pow, div_eq_mul_one_div (1 / 2 ^ j : ℝ) 2, mul_pow (1 / 2 ^ j : ℝ)]
      ring
    · rw [mixs Λ Λ' fun B => ind (T ⊆ B)]
      set K := (1 - H.η * (1 - 1 / 2 ^ j)) * (1 / 2 ^ j) ^ T.card with hK
      have a1 : 0 ≤ 1 - H.η * (1 - 1 / 2 ^ j) := by
        have := mul_le_mul H.η1 (by linarith : 1 - 1 / 2 ^ j ≤ (1 : ℝ)) (by linarith) zero_le_one
        linarith
      have K0 : 0 ≤ K := by positivity
      have s1 : ∑ x, Λ x * (ind (∀ p ∈ T, x p = true) * K)
          ≤ ∑ x, Λ x * ∑ B, Λ' x B * ind (T ⊆ B) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : Λ x = 0
        · rw [hx, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (h0 x)
        by_cases hT' : ∀ p ∈ T, x p = true
        · rw [ind_true hT', one_mul]
          exact (hr x hx).2.2.2 T (fun p hp => mem_filter.2 ⟨hT hp, hT' p hp⟩) hk
        · rw [ind_false hT', zero_mul]
          exact sum_nonneg fun B _ => mul_nonneg (hn x B) (ind_nonneg _)
      refine le_trans ?_ s1
      have s3 := lin_mul Λ (fun x => ind (∀ p ∈ T, x p = true)) K
      rw [s3]
      have s2 := (coin (R × L)).law_lower h1 (A := T) (Q := (1 + y) ^ T.card) (F := 1)
        (fun f f0 fd => h3 T f f0 fd) (one_le_pow₀ (by linarith))
        (f := fun x => ind (∀ p ∈ T, x p = true)) (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
        fun x x' h => ind_congr (forall_congr' fun p => forall_congr' fun hp => by rw [h p hp])
      rw [coin_all, mul_one] at s2
      have e1 : 1 - H.η * (1 - 1 / 2 ^ (j + 1))
          = 1 - (H.η * (1 / 2 ^ j / 2) + H.η * (1 - 1 / 2 ^ j)) := by rw [h2j']; ring
      rw [e1, h2j', div_eq_mul_one_div (1 / 2 ^ j : ℝ) 2, mul_pow (1 / 2 ^ j : ℝ),
        ← div_eq_mul_one_div]
      exact low_num y0 hk Q3 (mul_nonneg hη (by linarith)) (by positivity) (by positivity)
        (by linarith) s2

end HS
end
end Thick
