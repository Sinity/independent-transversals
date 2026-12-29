import Pointwise.Law

/-!
# A local lemma for functions (Lemmas 2.4 and 2.5 of the paper)

`Dom p q ν` says that a mean of `ν` of a nonnegative function of `m` variables is at most `q ^ m`
times the mean for independent variables. The hypothesis (5) of the paper is used in the form
"every law with `Dom p q` gives the event `k` probability at most `x k`". `Dom.tail` (Lemma 2.5)
proves it for large deviations.

The proof of `Loc.main` follows `Thick.Sys.local_lemma` in `lean-one-law/blocks/Prob.lean` of
Sinity/independent-transversals (commit 357dc02d), with the weaker hypothesis on the events.
-/

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] (p : V → Law β)

/-- Upper bounds with a factor `q` for each variable. -/
def Dom (q : ℝ) (ν : Law (V → β)) : Prop :=
  ∀ (A : Finset V) (f : (V → β) → ℝ), (∀ x, 0 ≤ f x) → Dep A f →
    ν.E f ≤ q ^ #A * (Law.pi p).E f

variable {κ : Type*} [Fintype κ]

/-- The hypotheses of the local lemma for the events `B k`. The event `B k` depends on the
variables in `vb k`. -/
structure Loc (q : ℝ) (B : κ → (V → β) → Prop) (vb : κ → Finset V) (x : κ → ℝ) : Prop where
  dep : ∀ k ω ω', (∀ v ∈ vb k, ω v = ω' v) → (B k ω ↔ B k ω')
  x0 : ∀ k, 0 ≤ x k
  x1 : ∀ k, x k < 1
  q1 : 1 ≤ q
  hq : ∀ v, ∏ k with v ∈ vb k, (1 - x k)⁻¹ ≤ q
  hx : ∀ ν, Dom p q ν → ∀ k, ν.E (fun ω => ind (B k ω)) ≤ x k

/-- none of the events in `s` occurs -/
def none' (B : κ → (V → β) → Prop) (s : Finset κ) (ω : V → β) : ℝ := ind (∀ k ∈ s, ¬ B k ω)

omit [Fintype V] [DecidableEq V] [Fintype β] [Fintype κ] in
lemma none'_nonneg (B : κ → (V → β) → Prop) (s : Finset κ) (ω : V → β) : 0 ≤ none' B s ω :=
  ind_nonneg _

omit [Fintype V] [DecidableEq V] [Fintype β] [Fintype κ] in
lemma none'_insert (B : κ → (V → β) → Prop) (s : Finset κ) (k : κ) (ω : V → β) :
    none' B (insert k s) ω = none' B s ω - ind (B k ω) * none' B s ω := by
  unfold none'
  have : (∀ j ∈ insert k s, ¬ B j ω) ↔ (¬ B k ω ∧ ∀ j ∈ s, ¬ B j ω) := by simp
  rw [ind_congr this, ind_and, ind_not]; ring

omit [Fintype V] [DecidableEq V] [Fintype β] [Fintype κ] in
lemma none'_mono (B : κ → (V → β) → Prop) {s t : Finset κ} (h : s ⊆ t) (ω : V → β) :
    none' B t ω ≤ none' B s ω := ind_mono fun hz i hi => hz i (h hi)

/-- probability that none of the events in `s` occurs -/
def Zz (B : κ → (V → β) → Prop) (s : Finset κ) : ℝ := (Law.pi p).E (none' B s)

/-- the law of independent variables conditional on none of the events in `s` -/
def cond (B : κ → (V → β) → Prop) (s : Finset κ) : Law (V → β) :=
  if h : 0 < Zz p B s then
    { w := fun ω => (Law.pi p).w ω * none' B s ω / Zz p B s
      nonneg := fun ω => div_nonneg (mul_nonneg ((Law.pi p).nonneg ω) (none'_nonneg B s ω)) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else Law.pi p

variable {p}

omit [Fintype κ] in
lemma cond_w {B : κ → (V → β) → Prop} {s : Finset κ} (h : 0 < Zz p B s) (ω : V → β) :
    (cond p B s).w ω = (Law.pi p).w ω * none' B s ω / Zz p B s := by
  unfold cond; rw [dite_eq_left h]

omit [Fintype κ] in
lemma cond_E {B : κ → (V → β) → Prop} {s : Finset κ} (h : 0 < Zz p B s) (f : (V → β) → ℝ) :
    (cond p B s).E f = (Law.pi p).E (fun ω => f ω * none' B s ω) / Zz p B s := by
  unfold Law.E
  simp only [cond_w h, sum_div]
  exact sum_congr rfl fun ω _ => by ring

omit [Fintype κ] in
lemma cond_supp {B : κ → (V → β) → Prop} {s : Finset κ} (h : 0 < Zz p B s) {ω : V → β}
    (hω : (cond p B s).w ω ≠ 0) : (∀ v, (p v).w (ω v) ≠ 0) ∧ ∀ k ∈ s, ¬ B k ω := by
  rw [cond_w h] at hω
  have h1 : (Law.pi p).w ω * none' B s ω ≠ 0 := fun h0 => hω (by rw [h0, zero_div])
  refine ⟨Law.pi_supp (left_ne_zero_of_mul h1), ?_⟩
  by_contra h2
  exact right_ne_zero_of_mul h1 (ind_false h2)

namespace Loc
variable {q : ℝ} {B : κ → (V → β) → Prop} {vb : κ → Finset V} {x : κ → ℝ} (H : Loc p q B vb x)
include H

/-- the events of `s` that do not involve `A` -/
lemma none_dep (s : Finset κ) (A : Finset V) :
    Dep Aᶜ (none' B (s.filter fun k => Disjoint (vb k) A)) := by
  refine dep_ind fun ω ω' h => forall₂_congr fun k hk => not_congr ?_
  refine H.dep k ω ω' fun v hv => h v ?_
  rw [mem_compl]
  exact fun hA => disjoint_left.1 (mem_filter.1 hk).2 hv hA

theorem main (s : Finset κ) : 0 < Zz p B s ∧ ∀ (A : Finset V) (f : (V → β) → ℝ),
    (∀ ω, 0 ≤ f ω) → Dep A f → Zz p B (s.filter fun k => Disjoint (vb k) A) ≤ q ^ #A * Zz p B s ∧
      (Law.pi p).E (fun ω => f ω * none' B s ω) ≤ q ^ #A * (Law.pi p).E f * Zz p B s := by
  have f1 : ∀ k, 1 ≤ (1 - x k)⁻¹ := fun k =>
    (one_le_inv₀ (by linarith [H.x1 k])).2 (by linarith [H.x0 k])
  induction s using Finset.strongInduction with
  | H s ih =>
  -- excluding one more event
  have step : ∀ t k, k ∉ t → insert k t ⊆ s →
      (1 - x k) * Zz p B t ≤ Zz p B (insert k t) := by
    intro t k hk hs
    have ht : t ⊂ s := (ssubset_insert hk).trans_subset hs
    obtain ⟨pos, ih1⟩ := ih t ht
    have dom : Dom p q (cond p B t) := fun A f f0 hf => by
      rw [cond_E pos, div_le_iff₀ pos]; exact (ih1 A f f0 hf).2
    have h1 := H.hx _ dom k
    rw [cond_E pos, div_le_iff₀ pos] at h1
    have h2 : Zz p B (insert k t)
        = Zz p B t - (Law.pi p).E (fun ω => ind (B k ω) * none' B t ω) := by
      unfold Zz; rw [← Law.E_sub]; congr 1; funext ω; exact none'_insert B t k ω
    rw [h2]; linarith
  have chain : ∀ r t : Finset κ, Disjoint r t → r ∪ t ⊆ s →
      (∏ k ∈ r, (1 - x k)) * Zz p B t ≤ Zz p B (r ∪ t) := by
    intro r
    induction r using Finset.induction_on with
    | empty => intro t _ _; simp
    | @insert k r hk ihr =>
      intro t hd hs
      rw [disjoint_insert_left] at hd
      rw [insert_union] at hs ⊢
      have h1 := ihr t hd.2 ((subset_insert _ _).trans hs)
      have h2 := step (r ∪ t) k (by simp [hk, hd.1]) hs
      rw [prod_insert hk, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith [H.x1 k])).trans h2
  have pos : 0 < Zz p B s := by
    have h := chain s ∅ (disjoint_empty_right _) (by simp)
    rw [union_empty] at h
    refine lt_of_lt_of_le ?_ h
    have : Zz p B ∅ = 1 := by
      unfold Zz none'
      simp only [notMem_empty, false_implies, implies_true]
      rw [ind_true trivial]; exact Law.E_const _ 1
    rw [this, mul_one]
    exact prod_pos fun k _ => by linarith [H.x1 k]
  refine ⟨pos, fun A f f0 hf => ?_⟩
  set s₁ := s.filter fun k => ¬ Disjoint (vb k) A with hs₁
  set s₂ := s.filter fun k => Disjoint (vb k) A with hs₂
  have hs : s₁ ∪ s₂ = s := by
    rw [union_comm]; exact filter_union_filter_not_eq _ _
  have hd : Disjoint s₁ s₂ := (disjoint_filter_filter_not s s _).symm
  have h2 : (∏ k ∈ s₁, (1 - x k)) * Zz p B s₂ ≤ Zz p B s := by
    have := chain s₁ s₂ hd hs.le
    rwa [hs] at this
  have h3 : ∏ k ∈ s₁, (1 - x k)⁻¹ ≤ q ^ #A := by
    have e : ∏ v ∈ A, ∏ k with v ∈ vb k, (1 - x k)⁻¹
        = ∏ k, ∏ v ∈ A, if v ∈ vb k then (1 - x k)⁻¹ else 1 := by
      rw [prod_comm]
      exact prod_congr rfl fun v _ => prod_filter _ _
    have g1 : ∀ k, ∀ v ∈ A, 1 ≤ if v ∈ vb k then (1 - x k)⁻¹ else 1 := fun k v _ => by
      split_ifs
      · exact f1 k
      · exact le_rfl
    calc ∏ k ∈ s₁, (1 - x k)⁻¹
        ≤ ∏ k ∈ s₁, ∏ v ∈ A, if v ∈ vb k then (1 - x k)⁻¹ else 1 := by
          refine prod_le_prod₀ (fun k _ => zero_le_one.trans (f1 k)) fun k hk => ?_
          obtain ⟨v, hv, hvA⟩ := not_disjoint_iff.1 (mem_filter.1 hk).2
          have h := prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.2 hvA)
            (fun v hv => zero_le_one.trans (g1 k v (singleton_subset_iff.2 hvA hv)))
            (fun v hv _ => g1 k v hv)
          rwa [prod_singleton, ite_eq_left hv] at h
      _ ≤ ∏ k, ∏ v ∈ A, if v ∈ vb k then (1 - x k)⁻¹ else 1 :=
          prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
            (fun k _ => zero_le_one.trans (one_le_prod₀ (g1 k))) fun k _ _ => one_le_prod₀ (g1 k)
      _ = _ := e.symm
      _ ≤ ∏ _v ∈ A, q := prod_le_prod₀ (fun v _ => prod_nonneg fun k _ =>
          zero_le_one.trans (f1 k)) fun v _ => H.hq v
      _ = q ^ #A := by rw [prod_const]
  have h4 : Zz p B s₂ ≤ (∏ k ∈ s₁, (1 - x k)⁻¹) * Zz p B s := by
    rw [prod_inv_distrib, ← div_eq_inv_mul, le_div_iff₀ (prod_pos fun k _ => by linarith [H.x1 k]),
      mul_comm]
    exact h2
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h3 pos.le)
  refine ⟨h5, ?_⟩
  have h1 : (Law.pi p).E (fun ω => f ω * none' B s ω) ≤ (Law.pi p).E f * Zz p B s₂ := by
    refine (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
      (none'_mono B (filter_subset _ s : s₂ ⊆ s) ω) (f0 ω)).trans_eq ?_
    exact Law.E_indep p disjoint_compl_right hf (H.none_dep s A)
  calc _ ≤ _ := h1
    _ ≤ (Law.pi p).E f * (q ^ #A * Zz p B s) :=
        mul_le_mul_of_nonneg_left h5 (Law.E_nonneg _ f0)
    _ = _ := by ring

lemma pos (s : Finset κ) : 0 < Zz p B s := (H.main s).1

/-- **Lemma 2.4, part 1.** -/
theorem dom (s : Finset κ) : Dom p q (cond p B s) := fun A f f0 hf => by
  rw [cond_E (H.pos s), div_le_iff₀ (H.pos s)]
  exact ((H.main s).2 A f f0 hf).2

/-- Part 1 with a second function of other variables. -/
theorem upper (s : Finset κ) {A C : Finset V} (hAC : Disjoint A C) {f g : (V → β) → ℝ}
    (f0 : ∀ ω, 0 ≤ f ω) (g0 : ∀ ω, 0 ≤ g ω) (hf : Dep A f) (hg : Dep C g) :
    (cond p B s).E (fun ω => f ω * g ω) ≤ q ^ #A * (Law.pi p).E f
      * (cond p B (s.filter fun k => Disjoint (vb k) A)).E g := by
  set s₂ := s.filter fun k => Disjoint (vb k) A with hs₂
  rw [cond_E (H.pos s), div_le_iff₀ (H.pos s), cond_E (H.pos s₂)]
  have h1 : (Law.pi p).E (fun ω => f ω * g ω * none' B s ω)
      ≤ (Law.pi p).E f * (Law.pi p).E (fun ω => g ω * none' B s₂ ω) := by
    refine (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
      (none'_mono B (filter_subset _ s : s₂ ⊆ s) ω) (mul_nonneg (f0 ω) (g0 ω))).trans_eq ?_
    rw [← Law.E_indep p disjoint_compl_right hf (B := Aᶜ)]
    · congr 1; funext ω; ring
    · refine Dep.mul (hg.mono fun v hv => ?_) (H.none_dep s A)
      rw [mem_compl]; exact fun hA => disjoint_left.1 hAC hA hv
  refine h1.trans ?_
  have h2 := ((H.main s).2 A (fun _ => 0) (fun _ => le_rfl) (fun _ _ _ => rfl)).1
  rw [← hs₂] at h2
  have h3 := H.pos s₂
  have h4 : 0 ≤ (Law.pi p).E (fun ω => g ω * none' B s₂ ω) :=
    Law.E_nonneg _ fun ω => mul_nonneg (g0 ω) (none'_nonneg B s₂ ω)
  have h5 : 0 ≤ (Law.pi p).E f := Law.E_nonneg _ f0
  calc _ = (Law.pi p).E f * ((Law.pi p).E (fun ω => g ω * none' B s₂ ω) / Zz p B s₂)
        * Zz p B s₂ := by field_simp
    _ ≤ (Law.pi p).E f * ((Law.pi p).E (fun ω => g ω * none' B s₂ ω) / Zz p B s₂)
        * (q ^ #A * Zz p B s) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Lemma 2.4, part 2.** Only the events that involve `A` lower the mean. -/
theorem lower (s : Finset κ) {A : Finset V} {f : (V → β) → ℝ} (f0 : ∀ ω, 0 ≤ f ω)
    (hf : Dep A f) : ∃ ρ, Dom p q ρ ∧ (Law.pi p).E f
      - ∑ k with ¬ Disjoint (vb k) A, ρ.E (fun ω => f ω * ind (B k ω)) ≤ (cond p B s).E f := by
  set s₂ := s.filter fun k => Disjoint (vb k) A with hs₂
  refine ⟨cond p B s₂, H.dom s₂, ?_⟩
  have p1 := H.pos s
  have p2 := H.pos s₂
  rw [cond_E p1]
  -- compare the numerators
  have h1 : (Law.pi p).E (fun ω => f ω * none' B s₂ ω)
      - ∑ k with ¬ Disjoint (vb k) A, (Law.pi p).E (fun ω => f ω * ind (B k ω) * none' B s₂ ω)
      ≤ (Law.pi p).E (fun ω => f ω * none' B s ω) := by
    rw [← Law.E_sum, ← Law.E_sub]
    refine Law.E_mono _ fun ω => ?_
    rw [← sum_mul, ← mul_sum, sub_le_iff_le_add, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (f0 ω)
    by_cases h2 : ∀ k ∈ s₂, ¬ B k ω
    · have e2 : none' B s₂ ω = 1 := ind_true h2
      rw [e2, mul_one]
      by_cases h : ∀ k ∈ s, ¬ B k ω
      · rw [show none' B s ω = 1 from ind_true h]
        linarith [sum_nonneg fun k (_ : k ∈ univ.filter fun k => ¬ Disjoint (vb k) A) =>
          ind_nonneg (B k ω)]
      · push Not at h
        obtain ⟨k, hk, hB⟩ := h
        have hk2 : k ∈ univ.filter fun k => ¬ Disjoint (vb k) A := by
          refine mem_filter.2 ⟨mem_univ _, fun hd => ?_⟩
          exact h2 k (mem_filter.2 ⟨hk, hd⟩) hB
        have h3 := single_le_sum (f := fun k => ind (B k ω)) (fun k _ => ind_nonneg _) hk2
        beta_reduce at h3
        rw [ind_true hB] at h3
        linarith [none'_nonneg B s ω]
    · rw [show none' B s₂ ω = 0 from ind_false h2, mul_zero, add_zero]
      exact none'_nonneg B s ω
  have h2 : (Law.pi p).E (fun ω => f ω * none' B s₂ ω) = (Law.pi p).E f * Zz p B s₂ :=
    Law.E_indep p disjoint_compl_right hf (H.none_dep s A)
  have h3 : Zz p B s ≤ Zz p B s₂ := Law.E_mono _ (none'_mono B (filter_subset _ s))
  have h4 : 0 ≤ (Law.pi p).E (fun ω => f ω * none' B s ω) :=
    Law.E_nonneg _ fun ω => mul_nonneg (f0 ω) (none'_nonneg B s ω)
  calc _ = ((Law.pi p).E (fun ω => f ω * none' B s₂ ω)
      - ∑ k with ¬ Disjoint (vb k) A,
        (Law.pi p).E (fun ω => f ω * ind (B k ω) * none' B s₂ ω)) / Zz p B s₂ := by
        rw [h2, sub_div, mul_div_assoc, div_self p2.ne', mul_one, sum_div]
        simp only [cond_E p2]
    _ ≤ (Law.pi p).E (fun ω => f ω * none' B s ω) / Zz p B s₂ := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left h4 p1 h3

end Loc

/-- **Lemma 2.5.** A large deviation of a sum of functions of single variables. -/
theorem Dom.tail {q : ℝ} {ν : Law (V → β)} (h : Dom p q ν) (q0 : 0 ≤ q) (Z : V → β → ℝ)
    {s μ τ ϑ : ℝ} (lam : ℝ) (s0 : 0 < s) (Z0 : ∀ v b, 0 ≤ Z v b) (Zs : ∀ v b, Z v b ≤ s)
    (hμ : ∑ v, (p v).E (Z v) ≤ μ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (hϑ : q * (1 + τ) ≤ 1 + ϑ) :
    ν.E (fun ω => ind (μ + lam ≤ ∑ v, Z v (ω v))) ≤ Real.exp (-(τ / s * (lam - ϑ * μ))) := by
  set t := τ / s with ht
  have t0 : 0 ≤ t := div_nonneg τ0 s0.le
  let φ : V → β → ℝ := fun v b => Real.exp (t * Z v b) - 1
  have φ0 : ∀ v b, 0 ≤ φ v b := fun v b =>
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg t0 (Z0 v b)))
  have φ1 : ∀ v b, φ v b ≤ (1 + τ) * t * Z v b := fun v b => by
    have y0 : 0 ≤ t * Z v b := mul_nonneg t0 (Z0 v b)
    have y1 : t * Z v b ≤ τ := by
      calc _ ≤ t * s := mul_le_mul_of_nonneg_left (Zs v b) t0
        _ = τ := div_mul_cancel₀ _ s0.ne'
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t * Z v b)
      (by rw [abs_of_nonneg y0]; linarith))).2
    change Real.exp (t * Z v b) - 1 ≤ _
    nlinarith
  have E0 : ∀ v, 0 ≤ (p v).E (φ v) := fun v => Law.E_nonneg _ (φ0 v)
  have h1 : ν.E (fun ω => ∏ v, (1 + φ v (ω v))) ≤ ∏ v, (1 + q * (p v).E (φ v)) := by
    simp only [prod_one_add]
    rw [Law.E_sum]
    refine sum_le_sum fun W _ => ?_
    refine (h W _ (fun ω => prod_nonneg fun v _ => φ0 v _) (dep_prod W φ)).trans_eq ?_
    rw [Law.pi_E_prod, prod_mul_distrib, prod_const]
  have h2 : ∏ v, (1 + q * (p v).E (φ v)) ≤ Real.exp (t * ((1 + ϑ) * μ)) := by
    calc _ ≤ ∏ v, Real.exp (q * (p v).E (φ v)) := by
          refine prod_le_prod₀ (fun v _ => by have := mul_nonneg q0 (E0 v); linarith)
            fun v _ => ?_
          rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ v, q * (p v).E (φ v)) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h3 : ∀ v, q * (p v).E (φ v) ≤ q * (1 + τ) * t * (p v).E (Z v) := fun v => by
            have h4 := Law.E_mono (p v) (φ1 v)
            rw [Law.E_smul] at h4
            calc _ ≤ q * ((1 + τ) * t * (p v).E (Z v)) := mul_le_mul_of_nonneg_left h4 q0
              _ = _ := by ring
          have h5 : 0 ≤ ∑ v, (p v).E (Z v) := sum_nonneg fun v _ => Law.E_nonneg _ (Z0 v)
          calc _ ≤ ∑ v, q * (1 + τ) * t * (p v).E (Z v) := sum_le_sum fun v _ => h3 v
            _ = q * (1 + τ) * t * ∑ v, (p v).E (Z v) := by rw [mul_sum]
            _ ≤ (1 + ϑ) * t * μ := by
                have h6 : 0 ≤ q * (1 + τ) := mul_nonneg q0 (by linarith)
                have h7 : 0 ≤ (1 + ϑ) * t := mul_nonneg (h6.trans hϑ) t0
                exact mul_le_mul (mul_le_mul_of_nonneg_right hϑ t0) hμ h5 h7
            _ = _ := by ring
  have h3 : ν.E (fun ω => ind (μ + lam ≤ ∑ v, Z v (ω v)))
      ≤ Real.exp (-(t * (μ + lam))) * ν.E (fun ω => ∏ v, (1 + φ v (ω v))) := by
    rw [← Law.E_smul]
    refine Law.E_mono _ fun ω => ?_
    have e : ∏ v, (1 + φ v (ω v)) = Real.exp (t * ∑ v, Z v (ω v)) := by
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun v _ => by change 1 + (Real.exp _ - 1) = _; ring
    rw [e, ← Real.exp_add]
    by_cases hω : μ + lam ≤ ∑ v, Z v (ω v)
    · rw [ind_true hω]
      refine Real.one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left hω t0]
    · rw [ind_false hω]; exact (Real.exp_pos _).le
  refine h3.trans ((mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- the condition on the numbers `x k` in terms of their sum -/
lemma prod_le_of_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ} {c : ℝ} (x0 : ∀ i ∈ s, 0 ≤ x i)
    (x1 : ∀ i ∈ s, x i ≤ 1 / 2) (h : ∑ i ∈ s, x i ≤ c) :
    ∏ i ∈ s, (1 - x i)⁻¹ ≤ Real.exp (2 * c) := by
  calc ∏ i ∈ s, (1 - x i)⁻¹ ≤ ∏ i ∈ s, Real.exp (2 * x i) := by
        refine prod_le_prod₀ (fun i hi => inv_nonneg.2 (by linarith [x1 i hi])) fun i hi => ?_
        have a := x0 i hi
        have b := x1 i hi
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith [Real.add_one_le_exp (2 * x i)]
    _ = Real.exp (∑ i ∈ s, 2 * x i) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by rw [← mul_sum]; linarith)

end
end Pointwise
