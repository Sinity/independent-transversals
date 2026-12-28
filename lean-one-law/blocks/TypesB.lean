import Types

/-!
# Random types, the law

A law of the types for which no load is too large, and the law of the final word given the lists.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Dat R V L J}

/-- mean of a function of the mode for the rows with the round `j` -/
lemma mean_one (v : V) (r : R) {j : ℕ} (hj : j < P.a.T) (C : Bool → ℝ) :
    ∑ τ, P.tw v τ * (ind (rd τ r = j) * C τ.1)
      = P.a.ε * (P.pm true v * C true + P.pm false v * C false) := by
  rw [tw_sum v (F1 := fun g => ind ((g r).val = j) * C true) (F2 := fun i => ind (i.val = j) * C false)
    (fun g i => by simp [rd]) (fun g i => by simp [rd])]
  have h1 : P.uT.E (fun g => ind ((g r).val = j) * C true) = P.a.ε * C true := by
    rw [P.uT.E_mul_const, P.uT.E_row r fun i => ind (i.val = j)]
    congr 1
    change ∑ i : Fin P.a.T, P.a.ε * ind (i.val = j) = _
    rw [sum_eq_single (⟨j, hj⟩ : Fin P.a.T)]
    · rw [ind_true rfl, mul_one]
    · intro i _ hi; rw [ind_false (fun h => hi (Fin.ext h)), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ i : Fin P.a.T, P.a.ε * (ind (i.val = j) * C false) = P.a.ε * C false := by
    rw [sum_eq_single (⟨j, hj⟩ : Fin P.a.T)]
    · rw [ind_true rfl, one_mul]
    · intro i _ hi; rw [ind_false (fun h => hi (Fin.ext h)), zero_mul, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]; ring

lemma mem_Bl {v : V} {r : R} : r ∈ P.Bl v ↔ P.β r = v := by simp [Bl]

variable (P) in
/-- blocks with alive conflicts -/
def ad (c : R → L → ℝ) (v u : V) : Prop :=
  ∃ r t r' t', P.β r = v ∧ c r t ≠ 0 ∧ P.β r' = u ∧ c r' t' ≠ 0 ∧ P.X r t r' t'

variable (P) in
def nbT (c : R → L → ℝ) (v : V) : Finset V := univ.filter fun u => u = v ∨ P.ad c v u

lemma nbT_symm {c : R → L → ℝ} {u v : V} (h : u ∈ P.nbT c v) : v ∈ P.nbT c u := by
  rcases (mem_filter.1 h).2 with h | ⟨r, t, r', t', h1, h2, h3, h4, h5⟩
  · exact mem_filter.2 ⟨mem_univ _, Or.inl h.symm⟩
  · exact mem_filter.2 ⟨mem_univ _, Or.inr ⟨r', t', r, t, h3, h4, h1, h2, P.symm _ _ _ _ h5⟩⟩

namespace Lst
variable {c : R → L → ℝ} (H : P.Lst c)
include H

lemma c0 (r : R) (t : L) : 0 ≤ c r t := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  rcases H.val r t with h | h
  · rw [h]
  · by_contra h'
    have := mul_neg_of_pos_of_neg (P.αp r t) (not_le.1 h')
    have : 0 < 1 / (2 * P.a.D) := by positivity
    linarith

lemma alive_card (w : R → L) (r : R) :
    ((univ.filter fun t => c r t ≠ 0).card : ℝ) ≤ 4 * P.a.D := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have h := (abs_le.1 ((H.t1 (P.β r) w).row (r := r) (mem_Bl.2 rfl) (notMem_empty _))).2
  have l := P.a.lam_le'
  have e1 := P.a.ε1
  have h1 : ∑ t ∈ univ.filter (fun t => c r t ≠ 0), 1 / (2 * P.a.D)
      ≤ ∑ t, P.S.α r t * c r t :=
    (sum_le_sum fun t ht => ((H.val r t).resolve_left (mem_filter.1 ht).2).ge).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
        mul_nonneg (P.S.α0 r t) (H.c0 r t))
  rw [sum_const, nsmul_eq_mul, mul_one_div] at h1
  have h2 := (div_le_iff₀ (by positivity)).1 (h1.trans (by linarith :
    ∑ t, P.S.α r t * c r t ≤ 2))
  linarith

lemma tot2 {r : R} {t : L} (h : c r t ≠ 0) :
    ∑ r', ∑ t', ind (c r' t' ≠ 0 ∧ P.X r t r' t') ≤ 2 * P.a.D := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  refine (H.tot r t h).trans (mul_le_mul_of_nonneg_right ?_ hD.le)
  linarith [P.θ1 r t, P.a.ζ1]

lemma nb_card (w : R → L) (v : V) :
    ((P.nbT c v).card : ℝ) ≤ 1 + 8 * P.a.k * P.a.D ^ 2 := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  let Y : R → L → Finset V := fun r t =>
    (univ.filter fun p : R × L => c p.1 p.2 ≠ 0 ∧ P.X r t p.1 p.2).image fun p => P.β p.1
  let F : R → Finset L := fun r => univ.filter fun t => c r t ≠ 0
  have hsub : P.nbT c v ⊆ {v} ∪ (P.Bl v).biUnion fun r => (F r).biUnion fun t => Y r t := by
    intro u hu
    rcases (mem_filter.1 hu).2 with h | ⟨r, t, r', t', h1, h3, h4, h6, h7⟩
    · exact mem_union_left _ (mem_singleton.2 h)
    · refine mem_union_right _ (mem_biUnion.2 ⟨r, mem_Bl.2 h1,
        mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, h3⟩, mem_image.2 ⟨(r', t'),
          mem_filter.2 ⟨mem_univ _, h6, h7⟩, h4⟩⟩⟩)
  have hY : ∀ r, ∀ t ∈ F r, ((Y r t).card : ℝ) ≤ 2 * P.a.D := by
    intro r t ht
    refine le_trans (Nat.cast_le.2 card_image_le) ?_
    refine le_trans (le_of_eq ?_) (H.tot2 (mem_filter.1 ht).2)
    rw [← Fintype.sum_prod_type', card_filter]
    push_cast
    exact sum_congr rfl fun p _ => by unfold ind; congr
  have h1 : ((P.nbT c v).card : ℝ) ≤ 1 + ∑ r ∈ P.Bl v, ∑ t ∈ F r, ((Y r t).card : ℝ) := by
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at h2
    have h3 : ((P.Bl v).biUnion fun r => (F r).biUnion fun t => Y r t).card
        ≤ ∑ r ∈ P.Bl v, ∑ t ∈ F r, (Y r t).card :=
      card_biUnion_le.trans (sum_le_sum fun r _ => card_biUnion_le)
    exact_mod_cast h2.trans (Nat.add_le_add_left h3 1)
  refine h1.trans (add_le_add_right ?_ 1)
  calc _ ≤ ∑ r ∈ P.Bl v, (4 * P.a.D) * (2 * P.a.D) := by
        refine sum_le_sum fun r hr => ?_
        refine (sum_le_sum fun t ht => hY r t ht).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (H.alive_card w r) (by positivity)
    _ = (P.Bl v).card * (8 * P.a.D ^ 2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ P.a.k * (8 * P.a.D ^ 2) := by
        have : ((P.Bl v).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size v
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

omit H in
lemma sh_bound (w : R → L) (m : V → Bool) (r : R) (t : L) :
    0 ≤ P.S.M {r} (P.f (m (P.β r)) (P.β r)) (update w r t) + P.a.ξ (P.Bl (P.β r)).card ∧
    P.S.M {r} (P.f (m (P.β r)) (P.β r)) (update w r t) + P.a.ξ (P.Bl (P.β r)).card
      ≤ P.a.K' + 1 := by
  constructor
  · exact add_nonneg (P.S.M_nonneg (P.f0 _ _) _ _) (P.a.ξ0 _)
  · refine add_le_add ?_ (P.a.ξ1 _ (P.size _))
    refine (P.S.E_le_of fun y => P.fK _ _ _).trans (P.a.KK.trans ?_)
    exact mul_le_of_le_one_right (by linarith [P.a.K'1]) P.a.η1

/-- one load is rarely too large -/
lemma LL_pr {nJ : ℕ} (C : P.a.Rare nJ) (w : R → L) {j : ℕ} (hj : j < P.a.T) {r : R} {t : L}
    (h : c r t ≠ 0) :
    P.tsys.Pr (fun τ => (P.θ r t + P.a.ζ / 20) * (P.a.ε * P.a.D) < P.LL w c τ j r t)
      ≤ Real.exp (C.τ₂ ^ 2 * (P.a.k * P.a.l * (P.a.K' + 1)) * (2 * (P.a.ε * P.a.D))
        - C.τ₂ * (P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D)) := by
  have l0 := P.a.l0
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have e0 := P.a.ε0
  have z0 := P.a.ζ0
  have hK := P.a.K'1
  let F : R → L → Prop := fun r' t' => c r' t' ≠ 0 ∧ P.X r t r' t'
  let C' : R → L → Bool → ℝ := fun r' t' b =>
    P.S.M {r'} (P.f b (P.β r')) (update w r' t') + P.a.ξ (P.Bl (P.β r')).card
  let G : V → (V → P.Ty) → ℝ := fun u τ => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * (ind (rd (τ u) r' = j) * C' r' t' (τ u).1)
  let g : V → ℝ := fun u => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * (P.a.ε * (1 + P.a.ζ / 40))
  have hG : ∀ τ, ∑ u, G u τ = P.LL w c τ j r t := fun τ => by
    refine Eq.trans ?_ (sum_fiberwise univ P.β _)
    refine sum_congr rfl fun u _ => sum_congr rfl fun r' hr' => sum_congr rfl fun t' _ => ?_
    have := (mem_filter.1 hr').2
    subst this
    refine Eq.trans ?_ (congrArg (· * C' r' t' (τ (P.β r')).1)
      (ind_and (rd (τ (P.β r')) r' = j) (F r' t'))).symm
    beta_reduce; ring
  have hg : ∑ u, g u = (∑ r', ∑ t', ind (F r' t')) * (P.a.ε * (1 + P.a.ζ / 40)) := by
    rw [show ∑ u, g u = _ from sum_fiberwise univ P.β _, sum_mul]
    exact sum_congr rfl fun r' _ => by rw [sum_mul]
  have hg1 : ∑ u, g u ≤ (P.θ r t + P.a.ζ / 200) * P.a.D * (P.a.ε * (1 + P.a.ζ / 40)) := by
    rw [hg]; exact mul_le_mul_of_nonneg_right (H.tot r t h) (by positivity)
  have z1 := P.a.ζ1
  have t0 := P.θ0 r t
  have t1 := P.θ1 r t
  have hg2 : ∑ u, g u ≤ 2 * (P.a.ε * P.a.D) := by
    refine hg1.trans ?_
    have : (P.θ r t + P.a.ζ / 200) * (1 + P.a.ζ / 40) ≤ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ P.a.ε * P.a.D)
    linarith
  have hg3 : ∑ u, g u + P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D
      ≤ (P.θ r t + P.a.ζ / 20) * (P.a.ε * P.a.D) := by
    have e1 := P.a.ε1
    have h1 : (P.θ r t + P.a.ζ / 200) * (1 + P.a.ζ / 40) + P.a.ε * (P.a.ζ / 20)
        ≤ P.θ r t + P.a.ζ / 20 := by nlinarith [mul_nonneg t0 z0.le, mul_nonneg z0.le z0.le]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ P.a.ε * P.a.D)
    nlinarith
  have wn : Nonempty (V → P.Ty) := by
    by_contra h'
    have h1 := P.tsys.wt_sum
    rw [not_nonempty_iff] at h'
    simp at h1
  have hh := P.tsys.tail_seq P.rk P.inj wn (G := G)
    (s := P.a.k * P.a.l * (P.a.K' + 1)) (t := C.τ₂) (u := P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D) (g := g)
    (fun u x => sum_nonneg fun r' _ => sum_nonneg fun t' _ =>
      mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (sh_bound w (fun _ => (x u).1) r' t').1))
    (fun u x => ?_) (fun u x x' hx => ?_) (fun u x => ?_) C.h2 C.s2
  · simp only [hG] at hh
    refine (P.tsys.Pr_mono fun τ hτ => lt_of_le_of_lt hg3 hτ).trans (hh.trans
      (Real.exp_le_exp.2 (sub_le_sub_right ?_ _)))
    exact mul_le_mul_of_nonneg_left hg2 (by positivity)
  · calc G u x ≤ ∑ r' ∈ univ.filter (fun r' => P.β r' = u), P.a.l * (P.a.K' + 1) := by
          refine sum_le_sum fun r' _ => ?_
          refine le_trans (sum_le_sum fun t' _ => ?_) ((sum_mul _ _ _).ge.trans
            (mul_le_mul_of_nonneg_right (H.deg r t r' h) (by linarith)))
          refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          have hs : 0 ≤ C' r' t' (x u).1 ∧ C' r' t' (x u).1 ≤ P.a.K' + 1 :=
            sh_bound w (fun _ => (x u).1) r' t'
          exact (mul_le_of_le_one_left hs.1 (ind_le_one _)).trans hs.2
      _ = (P.Bl u).card * (P.a.l * (P.a.K' + 1)) := by rw [sum_const, nsmul_eq_mul]; rfl
      _ ≤ P.a.k * (P.a.l * (P.a.K' + 1)) := by
          have : ((P.Bl u).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size u
          exact mul_le_mul_of_nonneg_right this (mul_nonneg l0 (by linarith))
      _ = _ := by ring
  · have : x u = x' u := hx u (mem_filter.2 ⟨mem_univ _, le_rfl⟩)
    simp only [G, this]
  · change ∑ y, P.tw u y * G u (update x u y) ≤ g u
    simp only [G, update_self, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun r' hr' => ?_
    rw [sum_comm]
    refine sum_le_sum fun t' _ => ?_
    have hu := (mem_filter.1 hr').2
    have e : ∑ y, P.tw u y * (ind (F r' t') * (ind (rd y r' = j) * C' r' t' y.1))
        = ind (F r' t') * ∑ y, P.tw u y * (ind (rd y r' = j) * C' r' t' y.1) := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [e, mean_one u r' hj]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ e0.le) (ind_nonneg _)
    have h1 := P.marg u r' hu (update w r' t')
    have h2 := P.pm1 u
    have h3 := P.a.ξζ _ (P.size u)
    change P.pm true u * (P.S.M {r'} (P.f true (P.β r')) (update w r' t') + P.a.ξ (P.Bl (P.β r')).card)
      + P.pm false u * (P.S.M {r'} (P.f false (P.β r')) (update w r' t') + P.a.ξ (P.Bl (P.β r')).card)
      ≤ _
    rw [hu]
    have h4 : (P.pm true u + P.pm false u) * P.a.ξ (P.Bl u).card ≤ P.a.ζ / 80 := by
      rw [h2, one_mul]; exact h3
    linarith

/-- `Ev` is rare -/
lemma Ev_pr {nJ : ℕ} (C : P.a.Rare nJ) (w : R → L) (v : V) :
    P.tsys.Pr (P.Ev w c v) ≤ C.p₀ := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  let e := Real.exp (C.τ₂ ^ 2 * (P.a.k * P.a.l * (P.a.K' + 1)) * (2 * (P.a.ε * P.a.D))
        - C.τ₂ * (P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have h1 : P.tsys.Pr (P.Ev w c v) ≤ P.tsys.Pr (fun τ => ∃ r ∈ P.Bl v,
      ∃ t ∈ univ.filter (fun t => c r t ≠ 0), ∃ j ∈ range P.a.T,
        (P.θ r t + P.a.ζ / 20) * (P.a.ε * P.a.D) < P.LL w c τ j r t) := by
    refine P.tsys.Pr_mono ?_
    rintro τ ⟨r, hr, t, ht, h⟩
    exact ⟨r, hr, t, mem_filter.2 ⟨mem_univ _, ht⟩, h⟩
  refine h1.trans ?_
  have h2 : ∀ r ∈ P.Bl v, P.tsys.Pr (fun τ => ∃ t ∈ univ.filter (fun t => c r t ≠ 0),
      ∃ j ∈ range P.a.T, (P.θ r t + P.a.ζ / 20) * (P.a.ε * P.a.D) < P.LL w c τ j r t)
      ≤ 4 * P.a.D * (P.a.T * e) := by
    intro r hr
    refine (P.tsys.Pr_exists_le _ _ (c := P.a.T * e) fun t ht => ?_).trans
      (mul_le_mul_of_nonneg_right (H.alive_card w r) (by positivity))
    refine (P.tsys.Pr_exists_le _ _ (c := e) fun j hj => ?_).trans (by rw [card_range])
    exact H.LL_pr C w (mem_range.1 hj) (mem_filter.1 ht).2
  refine (P.tsys.Pr_exists_le _ _ h2).trans ?_
  have : ((P.Bl v).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size v
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (C.b2.trans ?_)
  linarith [C.p00]

omit H in
lemma Ev_dep (w : R → L) (v : V) : Dep (P.nbT c v) fun τ => ind (P.Ev w c v τ) := by
  intro τ τ' h
  refine ind_congr ?_
  unfold Ev
  refine exists_congr fun r => and_congr_right fun hr => exists_congr fun t =>
    and_congr_right fun ht => exists_congr fun j => and_congr_right fun _ => ?_
  have : P.LL w c τ j r t = P.LL w c τ' j r t := by
    unfold LL sh
    refine sum_congr rfl fun r' _ => sum_congr rfl fun t' _ => ?_
    by_cases h' : c r' t' ≠ 0 ∧ P.X r t r' t'
    · have : τ (P.β r') = τ' (P.β r') := h _ (mem_filter.2 ⟨mem_univ _, Or.inr
        ⟨r, t, r', t', mem_Bl.1 hr, ht, rfl, h'.1, h'.2⟩⟩)
      rw [this]
    · rw [ind_false (fun h'' => h' h''.2), ind_false (fun h'' => h' h''.2), zero_mul, zero_mul]
  rw [this]

/-- a law of the types without a large load -/
lemma types_law {nJ : ℕ} (C : P.a.Rare nJ) (w : R → L) : ∃ Λ : (V → P.Ty) → ℝ,
    (∀ τ, 0 ≤ Λ τ) ∧ ∑ τ, Λ τ = 1 ∧
    (∀ τ, Λ τ ≠ 0 → (∀ v, ¬ P.Ev w c v τ) ∧ ∀ v, P.pm (τ v).1 v ≠ 0) ∧
    ∀ (A : Finset V) (f : (V → P.Ty) → ℝ), (∀ τ, 0 ≤ f τ) → Dep A f →
      ∑ τ, Λ τ * f τ ≤ (1 + 4 * C.m * C.p₀) ^ A.card * P.tsys.E f := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have hc : ∀ v, (P.nbT c v).card ≤ C.m := fun v => by
    have h4 : ((P.nbT c v).card : ℝ) ≤ C.m := by
      refine (H.nb_card w v).trans (le_trans ?_ C.hm)
      have : 0 ≤ 8 * P.a.k * P.a.D ^ 2 := by positivity
      nlinarith
    exact_mod_cast h4
  obtain ⟨Λ, h0, h1, h2, h3⟩ := P.tsys.rare_law (P.Ev w c) (P.nbT c) C.m1
    (fun u v h => nbT_symm h) hc (Ev_dep w) C.p00 (H.Ev_pr C w) C.small
  exact ⟨Λ, h0, h1, fun τ hτ => ⟨(h2 τ hτ).1, fun v => left_ne_zero_of_mul ((h2 τ hτ).2 v)⟩, h3⟩

end Lst
end Dat
end
end Thick
