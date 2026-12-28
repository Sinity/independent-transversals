import Pot

/-!
# Which blocks matter for a bad event

`nb v` is the set of the blocks that are joined with `v` by a conflict of two alive labels, together
with `v`. The new state of `v` depends on the choices of the blocks in `nb v`, and the bad events of
`v` depend on those in `nb2 v`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Proc R V L J)

/-- the block `u` has an alive label in conflict with an alive label of `v` -/
def adj (s : State R L) (i : ℕ) (v u : V) : Prop :=
  ∃ r t r' t', P.β r = v ∧ i ≤ s.ρ r ∧ s.c r t ≠ 0 ∧ P.β r' = u ∧ i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧
    P.X r t r' t'

def nb (s : State R L) (i : ℕ) (v : V) : Finset V := univ.filter fun u => u = v ∨ P.adj s i v u

def nb2 (s : State R L) (i : ℕ) (v : V) : Finset V :=
  univ.filter fun u => ∃ u' ∈ P.nb s i v, u ∈ P.nb s i u'

/-- the blocks that matter for the potentials of `v` -/
def dv (s : State R L) (i : ℕ) (v : V) : Finset V :=
  univ.filter fun u => u = v ∨ P.adj s i v u ∧ P.rk u < P.rk v

variable {P}
variable {i : ℕ} {s : State R L}

omit [Fintype V] [Fintype J] in
lemma adj_symm {u v : V} (h : P.adj s i u v) : P.adj s i v u := by
  obtain ⟨r, t, r', t', h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨r', t', r, t, h4, h5, h6, h1, h2, h3, P.symm _ _ _ _ h7⟩

lemma mem_nb {u v : V} : u ∈ P.nb s i v ↔ u = v ∨ P.adj s i v u := by simp [nb]
lemma self_nb (v : V) : v ∈ P.nb s i v := mem_nb.2 (Or.inl rfl)
lemma nb_symm {u v : V} (h : u ∈ P.nb s i v) : v ∈ P.nb s i u :=
  mem_nb.2 ((mem_nb.1 h).imp Eq.symm adj_symm)
lemma mem_nb2 {u v : V} : u ∈ P.nb2 s i v ↔ ∃ u' ∈ P.nb s i v, u ∈ P.nb s i u' := by simp [nb2]
lemma nb_nb2 (v : V) : P.nb s i v ⊆ P.nb2 s i v := fun u h => mem_nb2.2 ⟨v, self_nb v, h⟩
lemma nb2_symm (u v : V) (h : u ∈ P.nb2 s i v) : v ∈ P.nb2 s i u := by
  obtain ⟨u', h1, h2⟩ := mem_nb2.1 h
  exact mem_nb2.2 ⟨u', nb_symm h2, nb_symm h1⟩
lemma dv_nb (v : V) : P.dv s i v ⊆ P.nb s i v := fun u h => by
  have := (mem_filter.1 h).2
  exact mem_nb.2 (this.imp_right And.left)
lemma dv_upto (v : V) : P.dv s i v ⊆ upto P.rk v := fun u h => by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases (mem_filter.1 h).2 with h | h
  · rw [h]
  · exact h.2.le
lemma self_dv (v : V) : v ∈ P.dv s i v := mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩

/-- hits come from neighbours -/
lemma hb_nb {u : V} {y : R → L} {r : R} {t : L} (h : P.hb s i u y r t) : P.adj s i (P.β r) u := by
  obtain ⟨h1, h2, r', h3, h4, h5⟩ := h
  have h6 := mem_act.1 h3
  exact ⟨r, t, r', y r', rfl, h1, h2, h6.1, h6.2.ge, h4, h5⟩

lemma cut_congr {x x' : V → R → L} {v : V} (h : ∀ u ∈ P.dv s i v, x u = x' u) (y : R → L) :
    P.cut s i x v y ↔ P.cut s i x' v y := by
  unfold cut
  refine exists_congr fun r => and_congr_right fun hr => exists_congr fun u =>
    and_congr_right fun hu => ?_
  have hv := (mem_act.1 hr).1
  constructor
  · intro h1
    have h2 : u ∈ P.dv s i v := mem_filter.2 ⟨mem_univ _, Or.inr ⟨hv ▸ hb_nb h1, hu⟩⟩
    rwa [← h u h2]
  · intro h1
    have h2 : u ∈ P.dv s i v := mem_filter.2 ⟨mem_univ _, Or.inr ⟨hv ▸ hb_nb h1, hu⟩⟩
    rwa [h u h2]

lemma rej_congr {x x' : V → R → L} {v : V} (h : ∀ u ∈ P.dv s i v, x u = x' u) :
    P.rej s i x v ↔ P.rej s i x' v := by
  unfold rej cp
  rw [h v (self_dv v), cut_congr h]
  refine and_congr_right fun _ => ?_
  have : ∀ y, ind (P.cut s i x v y) = ind (P.cut s i x' v y) := fun y => ind_congr (cut_congr h y)
  simp only [this]

lemma ub_dep (κ : ℕ → R → ℝ) (v : V) (j : J) (T : Finset R) (z : R → L) :
    Dep (P.dv s i v) (P.ub s i κ v j T z) := fun x x' h => by
  unfold ub
  rw [h v (self_dv v)]
  by_cases hr : P.rej s i x v
  · rw [ite_eq_left hr, ite_eq_left ((rej_congr h).1 hr)]
  · rw [ite_eq_right hr, ite_eq_right (fun h' => hr ((rej_congr h).2 h'))]

lemma step_c_congr {x x' : V → R → L} {r : R} (h : ∀ u ∈ P.nb s i (P.β r), x u = x' u) (t : L) :
    (P.step s i x).c r t = (P.step s i x').c r t := by
  rw [step_c, step_c]
  congr 2
  refine ind_congr (forall_congr' fun u => not_congr ?_)
  constructor
  · intro h1; rwa [← h u (mem_nb.2 (Or.inr (hb_nb h1)))]
  · intro h1; rwa [h u (mem_nb.2 (Or.inr (hb_nb h1)))]

/-- a load in a later round, by the potentials -/
lemma vl_new (hi : i < P.a.T) (x : V → R → L) {r : R} (hr : i < s.ρ r) (t : L) :
    P.vl (P.step s i x) (i + 1) r t
      = P.ub s i (fun _ _ => 1) (P.β r) P.j₀ {r} (update s.w r t) x := by
  have hT : ({r} : Finset R) ⊆ P.Bl (P.β r) := singleton_subset_iff.2 (mem_Bl.2 rfl)
  have hn : r ∉ (P.step s i x).A (i + 1) := fun h => by
    rcases (mem_A' hi).1 h with h | h <;> omega
  have h1 := rat_new (P := P) (s := s) hi (x := x) (j := P.j₀) hT (z := update s.w r t)
    (z' := update (P.step s i x).w r t) fun r' hr' _ => by
      rw [mem_singleton.1 hr', update_self, update_self]
  rw [P.hj] at h1
  unfold vl ub
  rw [h1, n_new hi, P.hj]
  simp only [prod_const_one, mul_one]
  have h2 : ∀ r' ∈ ({r} : Finset R) ∩ P.act s i (P.β r), x (P.β r) r' = update s.w r t r' := by
    intro r' h'
    have h3 := mem_inter.1 h'
    have h4 := (mem_act.1 h3.2).2
    rw [mem_singleton.1 h3.1] at h4; omega
  split_ifs with h
  · rfl
  · rw [ind_true h2, one_mul]

lemma wo_new (hi : i < P.a.T) (x : V → R → L) (r : R) (hr : i ≤ s.ρ r) :
    P.wo (P.step s i x) (i + 1) r = if s.ρ r = i then ind (P.rej s i x (P.β r))
      else P.wo s i r := by
  unfold wo
  rw [step_ρ]
  by_cases h : s.ρ r = i
  · by_cases h' : P.rej s i x (P.β r)
    · simp only [h, h', and_self, ite_true]
      rw [ite_eq_left (by omega), ind_true trivial]
    · simp only [h, h', and_false, ite_false, ite_true]
      rw [ite_eq_right (by omega), ind_false id]
  · simp only [h, false_and, ite_false]
    rw [ite_eq_left (by omega), ite_eq_left hr]

/-! ### The bad events are local -/

lemma E1_dep (v : V) {x x' : V → R → L} (h : ∀ u ∈ P.nb s i v, x u = x' u) :
    P.E1 s i v x ↔ P.E1 s i v x' := by
  unfold E1 TS
  refine exists_congr fun r => and_congr_right fun hr => ?_
  have hc := step_c_congr (P := P) (s := s) (i := i) (x := x) (x' := x') (r := r)
    (by rw [mem_Bl.1 hr]; exact h)
  simp only [hc]

lemma E2_dep (hi : i < P.a.T) (v : V) {x x' : V → R → L} (h : ∀ u ∈ P.nb2 s i v, x u = x' u) :
    P.E2 s i v x ↔ P.E2 s i v x' := by
  unfold E2
  refine exists_congr fun r => and_congr_right fun hr => and_congr_right fun hρ =>
    exists_congr fun t => and_congr_right fun ht => exists_congr fun j =>
      and_congr_right fun hj => ?_
  have : P.QN s i x j r t = P.QN s i x' j r t := by
    refine sum_congr rfl fun r' _ => sum_congr rfl fun t' _ => ?_
    by_cases h' : s.ρ r' = j ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t'
    · have hj' := mem_Ioo.1 hj
      have hr' : i < s.ρ r' := by omega
      congr 1
      rw [vl_new hi x hr', vl_new hi x' hr']
      refine ub_dep _ _ _ _ _ _ _ fun u hu => h u (mem_nb2.2 ⟨P.β r', ?_, dv_nb _ hu⟩)
      exact mem_nb.2 (Or.inr ⟨r, t, r', t', mem_Bl.1 hr, hρ, ht, rfl, hr'.le, h'.2.1, h'.2.2⟩)
    · rw [ind_false h']; simp
  rw [this]

lemma E3_dep (hi : i < P.a.T) (v : V) {x x' : V → R → L} (h : ∀ u ∈ P.nb2 s i v, x u = x' u) :
    P.E3 s i v x ↔ P.E3 s i v x' := by
  unfold E3
  refine exists_congr fun r => and_congr_right fun hr => and_congr_right fun hρ =>
    exists_congr fun t => and_congr_right fun ht => ?_
  have : P.ON s i x r t = P.ON s i x' r t := by
    refine sum_congr rfl fun r' _ => sum_congr rfl fun t' _ => ?_
    by_cases h' : i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t'
    · congr 1
      rw [wo_new hi x r' h'.1, wo_new hi x' r' h'.1]
      have e : P.rej s i x (P.β r') ↔ P.rej s i x' (P.β r') := by
        refine rej_congr fun u hu => h u (mem_nb2.2 ⟨P.β r', ?_, dv_nb _ hu⟩)
        exact mem_nb.2 (Or.inr ⟨r, t, r', t', mem_Bl.1 hr, hρ, ht, rfl, h'.1, h'.2.1, h'.2.2⟩)
      rw [ind_congr e]
    · rw [ind_false h']; simp
  rw [this]

/-! ### Numbers -/

namespace Inv
variable (I : P.Inv i s)
include I

/-- number of alive labels in a row -/
lemma alive_card (hi : i ≤ P.a.T) {r : R} (hr : i ≤ s.ρ r) :
    ((univ.filter fun t => s.c r t ≠ 0).card : ℝ) ≤ 4 * P.a.D := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have h := (abs_le.1 ((I.t1 (P.β r)).row (mem_Bl.2 rfl) fun h => by
    have := State.mem_A.1 h; omega)).2
  have e := (P.a.err_bounds hi).2
  have l := P.a.lam_le'
  have e1 := P.a.ε1
  have h1 : ∑ t ∈ univ.filter (fun t => s.c r t ≠ 0), 1 / (2 * P.a.D)
      ≤ ∑ t, P.S.α r t * s.c r t :=
    (sum_le_sum fun t ht => I.clo r t hr (mem_filter.1 ht).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
        mul_nonneg (P.S.α0 r t) (I.c0 r t))
  rw [sum_const, nsmul_eq_mul, mul_one_div] at h1
  have h2 := (div_le_iff₀ (by positivity)).1 (h1.trans (by linarith :
    ∑ t, P.S.α r t * s.c r t ≤ 2))
  linarith

lemma nb_card (hi : i ≤ P.a.T) (v : V) :
    ((P.nb s i v).card : ℝ) ≤ 1 + 8 * P.a.k * P.a.D ^ 2 := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  let Y : R → L → Finset V := fun r t =>
    (univ.filter fun p : R × L => i ≤ s.ρ p.1 ∧ s.c p.1 p.2 ≠ 0 ∧ P.X r t p.1 p.2).image
      fun p => P.β p.1
  let F : R → Finset L := fun r => univ.filter fun t => s.c r t ≠ 0
  let B : Finset R := (P.Bl v).filter fun r => i ≤ s.ρ r
  have hsub : P.nb s i v ⊆ {v} ∪ B.biUnion fun r => (F r).biUnion fun t => Y r t := by
    intro u hu
    rcases mem_nb.1 hu with h | ⟨r, t, r', t', h1, h2, h3, h4, h5, h6, h7⟩
    · exact mem_union_left _ (mem_singleton.2 h)
    · refine mem_union_right _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨mem_Bl.2 h1, h2⟩,
        mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, h3⟩, mem_image.2 ⟨(r', t'),
          mem_filter.2 ⟨mem_univ _, h5, h6, h7⟩, h4⟩⟩⟩)
  have hY : ∀ r ∈ B, ∀ t ∈ F r, ((Y r t).card : ℝ) ≤ 2 * P.a.D := by
    intro r hr t ht
    refine le_trans (Nat.cast_le.2 card_image_le) ?_
    refine le_trans (le_of_eq ?_) (I.tot r t (mem_filter.1 hr).2 (mem_filter.1 ht).2)
    rw [← Fintype.sum_prod_type', card_filter]
    push_cast
    exact sum_congr rfl fun p _ => by unfold ind; congr
  have h1 : ((P.nb s i v).card : ℝ) ≤ 1 + ∑ r ∈ B, ∑ t ∈ F r, ((Y r t).card : ℝ) := by
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at h2
    have h3 : (B.biUnion fun r => (F r).biUnion fun t => Y r t).card
        ≤ ∑ r ∈ B, ∑ t ∈ F r, (Y r t).card :=
      card_biUnion_le.trans (sum_le_sum fun r _ => card_biUnion_le)
    exact_mod_cast h2.trans (Nat.add_le_add_left h3 1)
  refine h1.trans (add_le_add_right ?_ 1)
  calc _ ≤ ∑ r ∈ B, (4 * P.a.D) * (2 * P.a.D) := by
        refine sum_le_sum fun r hr => ?_
        refine (sum_le_sum fun t ht => hY r hr t ht).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (I.alive_card hi (mem_filter.1 hr).2) (by positivity)
    _ = B.card * (8 * P.a.D ^ 2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ P.a.k * (8 * P.a.D ^ 2) := by
        have : (B.card : ℝ) ≤ P.a.k := by
          exact_mod_cast (card_le_card (filter_subset _ _)).trans (P.size v)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

lemma nb2_card (hi : i ≤ P.a.T) (v : V) :
    ((P.nb2 s i v).card : ℝ) ≤ (1 + 8 * P.a.k * P.a.D ^ 2) ^ 2 := by
  have hsub : P.nb2 s i v ⊆ (P.nb s i v).biUnion fun u => P.nb s i u := fun u hu => by
    obtain ⟨u', h1, h2⟩ := mem_nb2.1 hu
    exact mem_biUnion.2 ⟨u', h1, h2⟩
  have h1 : ((P.nb2 s i v).card : ℝ) ≤ ∑ u ∈ P.nb s i v, ((P.nb s i u).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ((sum_le_sum fun u _ => I.nb_card hi u).trans ?_)
  rw [sum_const, nsmul_eq_mul, pow_two (1 + 8 * (P.a.k : ℝ) * P.a.D ^ 2)]
  exact mul_le_mul_of_nonneg_right (I.nb_card hi v) (by positivity)

end Inv
end Proc
end
end Thick
