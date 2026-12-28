import Keep

/-!
# Potentials

`pot` is `U_B` (with `T` nonempty, `h = 1`) and `V_B` (with `T = ∅`) of the paper in one
formula. `ub` is an upper bound for its value after the round that does not depend on later blocks.
`ub_mean`: the mean of `ub` over the choice of the block is at most the old value.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Proc R V L J)

/-- potential of a block -/
def pot (s : State R L) (i : ℕ) (κ : ℕ → R → ℝ) (v : V) (j : J) (T : Finset R) (z : R → L) : ℝ :=
  (P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z + P.a.ξ (P.n s i v))
    * ∏ r ∈ T \ s.A i, κ (s.ρ r) r

/-- the ratio after a choice `y` that is not rejected -/
def rat' (s : State R L) (i : ℕ) (v : V) (j : J) (T : Finset R) (z y : R → L) : ℝ :=
  P.S.M (s.A i ∩ P.Bl v ∪ P.act s i v ∪ T) (fun y => P.φ v y * P.h v j y)
      ((s.A i ∩ P.Bl v ∪ P.act s i v).piecewise ((s.A i ∩ P.Bl v).piecewise s.w y) z)
    / P.S.M (s.A i ∩ P.Bl v ∪ P.act s i v) (P.φ v) ((s.A i ∩ P.Bl v).piecewise s.w y)

/-- bound for the potential after the round -/
def ub (s : State R L) (i : ℕ) (κ : ℕ → R → ℝ) (v : V) (j : J) (T : Finset R) (z : R → L)
    (x : V → R → L) : ℝ :=
  if P.rej s i x v then
    (P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z + P.a.ξ (P.n s i v))
      * ∏ r ∈ T \ s.A i, κ (if s.ρ r = i then P.a.T else s.ρ r) r
  else ind (∀ r ∈ T ∩ P.act s i v, x v r = z r)
    * (P.rat' s i v j T z (x v) + P.a.ξ (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card)
      * ∏ r ∈ (T \ s.A i) \ P.act s i v, κ (s.ρ r) r

variable {P}
variable {i : ℕ} {s : State R L}

lemma cut_update (x : V → R → L) (v : V) (y y' : R → L) :
    P.cut s i (update x v y) v y' ↔ P.cut s i x v y' := by
  unfold cut
  refine exists_congr fun r => and_congr_right fun _ => exists_congr fun u =>
    and_congr_right fun h => ?_
  rw [update_of_ne]
  rintro rfl; exact lt_irrefl _ h

lemma cp_update (x : V → R → L) (v : V) (y : R → L) :
    P.cp s i (update x v y) v = P.cp s i x v := by
  unfold cp
  exact sum_congr rfl fun y' _ => by rw [ind_congr (cut_update x v y y')]

lemma rej_update (x : V → R → L) (v : V) (y : R → L) :
    P.rej s i (update x v y) v ↔ P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p := by
  unfold rej; rw [cp_update, cut_update, update_self]

lemma n_new (hi : i < P.a.T) {x : V → R → L} {v : V} : P.n (P.step s i x) (i + 1) v
    = if P.rej s i x v then P.n s i v
      else (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card := by
  unfold n
  split_ifs with h
  · congr 1
    ext r
    have := congrArg (r ∈ ·) (A_rej hi h)
    simp only [mem_inter, eq_iff_iff] at this
    simp only [mem_sdiff]; tauto
  · congr 1
    rw [← A_not_rej hi h]
    ext r; simp only [mem_sdiff, mem_inter]; tauto

lemma T_new (hi : i < P.a.T) {x : V → R → L} {v : V} {T : Finset R} (hT : T ⊆ P.Bl v) :
    T \ (P.step s i x).A (i + 1)
    = if P.rej s i x v then T \ s.A i else (T \ s.A i) \ P.act s i v := by
  have e : ∀ B : Finset R, T \ B = T \ (B ∩ P.Bl v) := fun B => by
    ext r; simp only [mem_sdiff, mem_inter]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.1⟩, fun h => ⟨h.1, fun h' => h.2 ⟨h', hT h.1⟩⟩⟩
  split_ifs with h
  · rw [e, A_rej hi h, ← e]
  · rw [e, A_not_rej hi h, sdiff_sdiff_left]
    ext r; simp only [mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h' => h2 (h'.imp_left fun h3 => ⟨h3, hT h1⟩)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h' => h2 (h'.imp_left fun h3 => h3.1)⟩

/-- the ratio after the round -/
lemma rat_new (hi : i < P.a.T) {x : V → R → L} {v : V} {j : J} {T : Finset R} (hT : T ⊆ P.Bl v)
    {z z' : R → L} (hz : ∀ r ∈ T, r ∉ (P.step s i x).A (i + 1) → z' r = z r) :
    P.S.rat ((P.step s i x).A (i + 1)) (P.step s i x).w (P.Bl v) (P.φ v) (P.h v j) T z'
      = if P.rej s i x v then P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z
        else P.rat' s i v j T z (x v) := by
  have hz' : ∀ r ∈ T, r ∉ (P.step s i x).A (i + 1) ∩ P.Bl v → z' r = z r := fun r hr h =>
    hz r hr fun h' => h (mem_inter.2 ⟨h', hT hr⟩)
  split_ifs with h
  · unfold rat
    rw [A_rej hi h] at hz' ⊢
    congr 1
    · refine P.S.M_congr _ _ fun r hr => ?_
      by_cases h1 : r ∈ s.A i ∩ P.Bl v
      · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h1, w_old h1]
      · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h1,
          hz' r ((mem_union.1 hr).resolve_left h1) h1]
    · exact P.S.M_congr _ _ fun r hr => w_old hr
  · unfold rat rat'
    rw [A_not_rej hi h] at hz' ⊢
    congr 1
    · refine P.S.M_congr _ _ fun r hr => ?_
      by_cases h1 : r ∈ s.A i ∩ P.Bl v ∪ P.act s i v
      · rw [piecewise_eq_of_mem (s.A i ∩ P.Bl v ∪ P.act s i v) _ z' h1,
          piecewise_eq_of_mem (s.A i ∩ P.Bl v ∪ P.act s i v) _ z h1, w_new h1]
      · rw [piecewise_eq_of_notMem (s.A i ∩ P.Bl v ∪ P.act s i v) _ z' h1,
          piecewise_eq_of_notMem (s.A i ∩ P.Bl v ∪ P.act s i v) _ z h1,
          hz' r ((mem_union.1 hr).resolve_left h1) h1]
    · exact P.S.M_congr _ _ fun r hr => w_new hr

/-- the potential after the round, for a word that is still possible -/
lemma pot_new (hi : i < P.a.T) {κ : ℕ → R → ℝ} {x : V → R → L} {v : V} {j : J} {T : Finset R}
    (hT : T ⊆ P.Bl v) {z : R → L}
    (hz : ∀ r ∈ T, r ∈ (P.step s i x).A (i + 1) → z r = (P.step s i x).w r) :
    P.pot (P.step s i x) (i + 1) κ v j T z = P.ub s i κ v j T z x := by
  unfold pot ub
  rw [rat_new hi hT fun _ _ _ => rfl, n_new hi, T_new hi hT]
  split_ifs with h
  · congr 1
    refine prod_congr rfl fun r hr => ?_
    rw [step_ρ, mem_Bl.1 (hT (mem_sdiff.1 hr).1)]
    simp only [h, and_true]
  · have h1 : ∀ r ∈ T ∩ P.act s i v, x v r = z r := fun r hr => by
      have h2 := mem_inter.1 hr
      have h3 := mem_act.1 h2.2
      rw [hz r h2.1 ((mem_A' hi).2 (Or.inr ⟨h3.2, by rw [h3.1]; exact h⟩)), step_w,
        ite_eq_left h3.2, h3.1]
    rw [ind_true h1, one_mul]
    congr 1
    refine prod_congr rfl fun r hr => ?_
    rw [step_ρ, ite_eq_right]
    rintro ⟨h2, h3⟩
    rw [mem_Bl.1 (hT (mem_sdiff.1 (mem_sdiff.1 hr).1).1)] at h3
    exact h h3

namespace Inv
variable (I : P.Inv i s)
include I

lemma rat0 (v : V) (j : J) (T : Finset R) (z : R → L) :
    0 ≤ P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z :=
  div_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.φ0 _ y) (P.h0 _ _ y)) _ _) (I.M0 v).le

lemma pot0 {κ : ℕ → R → ℝ} (κ0 : ∀ m r, 0 ≤ κ m r) (v : V) (j : J) (T : Finset R) (z : R → L) :
    0 ≤ P.pot s i κ v j T z :=
  mul_nonneg (add_nonneg (I.rat0 v j T z) (P.a.ξ0 _)) (prod_nonneg fun _ _ => κ0 _ _)

lemma ub0 {κ : ℕ → R → ℝ} (κ0 : ∀ m r, 0 ≤ κ m r) (v : V) (j : J) (T : Finset R) (z : R → L)
    (x : V → R → L) : 0 ≤ P.ub s i κ v j T z x := by
  unfold ub
  split_ifs
  · exact mul_nonneg (add_nonneg (I.rat0 v j T z) (P.a.ξ0 _)) (prod_nonneg fun _ _ => κ0 _ _)
  · refine mul_nonneg (mul_nonneg (ind_nonneg _) (add_nonneg (div_nonneg
      (P.S.M_nonneg (fun y => mul_nonneg (P.φ0 _ y) (P.h0 _ _ y)) _ _)
      (P.S.M_nonneg (P.φ0 _) _ _)) (P.a.ξ0 _))) (prod_nonneg fun _ _ => κ0 _ _)

/-- probability of a rejection, given the earlier blocks -/
lemma rej_mean (x : V → R → L) (v : V) : ∑ y, P.q s i v y
    * ind (P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p) ≤ P.a.p := by
  by_cases h : P.cp s i x v ≤ P.a.p
  · have e : ∑ y, P.q s i v y * ind (P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p)
        = P.cp s i x v := sum_congr rfl fun y _ => by rw [ind_congr (and_iff_left h)]
    exact e.trans_le h
  · refine le_trans (le_of_eq ?_) P.a.p0
    exact sum_eq_zero fun y _ => by rw [ind_false (fun h' => h h'.2), mul_zero]

/-- **The potential of a block does not increase in the mean.** -/
theorem ub_mean (hi : i < P.a.T) {κ : ℕ → R → ℝ} (κ0 : ∀ m r, 0 ≤ κ m r)
    (κ3 : ∀ r, κ P.a.T r ≤ 3 * κ i r) {v : V} {j : J} {T : Finset R} (hT : T ⊆ P.Bl v)
    {z : R → L} (hz : Usable (s.A i) s.w s.c T z)
    (κc : ∀ r ∈ T ∩ P.act s i v, P.S.α r (z r) * s.c r (z r) ≤ κ i r) (x : V → R → L) :
    ∑ y, P.q s i v y * P.ub s i κ v j T z (update x v y) ≤ P.pot s i κ v j T z := by
  have hu : ∀ y, P.ub s i κ v j T z (update x v y)
      = if P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p then
        (P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z + P.a.ξ (P.n s i v))
          * ∏ r ∈ T \ s.A i, κ (if s.ρ r = i then P.a.T else s.ρ r) r
        else ind (∀ r ∈ T ∩ P.act s i v, y r = z r)
          * (P.rat' s i v j T z y + P.a.ξ (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card)
            * ∏ r ∈ (T \ s.A i) \ P.act s i v, κ (s.ρ r) r := fun y => by
    unfold ub
    rw [update_self]
    simp only [rej_update]
  simp only [hu]
  rcases (P.act s i v).eq_empty_or_nonempty with h | ⟨r₀, hr₀⟩
  · -- nothing happens
    have hc : ∀ y, ¬ (P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p) := by
      rintro y ⟨⟨r, hr, _⟩, _⟩
      rw [h] at hr; exact notMem_empty r hr
    have e : ∀ y, P.rat' s i v j T z y
        = P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (P.h v j) T z := fun y => by
      unfold rat' rat
      rw [h, union_empty]
      congr 1
      · refine P.S.M_congr _ _ fun r hr => ?_
        by_cases h1 : r ∈ s.A i ∩ P.Bl v
        · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h1,
            piecewise_eq_of_mem _ _ _ h1]
        · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h1]
      · exact P.S.M_congr _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
    have en : (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card = P.n s i v := by
      unfold n; rw [h, union_empty]; congr 1
      ext r; simp only [mem_sdiff, mem_inter]; tauto
    have et : ∀ y : R → L, ind (∀ r ∈ T ∩ P.act s i v, y r = z r) = 1 := fun y => by
      rw [h, inter_empty]; exact ind_true (by simp)
    simp only [ite_eq_right (hc _), e, en, et, one_mul]
    rw [← sum_mul, I.q1 hi.le, one_mul, h, sdiff_empty]
    exact le_rfl
  · -- the block acts
    have hr := act_sub s i v hr₀
    have hρ := (mem_act.1 hr₀).2
    have hη := I.eta hr hρ.ge
    have hlt : (P.Bl v \ (s.A i ∩ P.Bl v ∪ P.act s i v)).card < P.n s i v := by
      refine card_lt_card ((ssubset_iff_of_subset fun r h => ?_).2 ⟨r₀, ?_, ?_⟩)
      · simp only [mem_sdiff, mem_union, mem_inter] at h ⊢; tauto
      · exact mem_sdiff.2 ⟨hr, disjoint_left.1 (act_dis s i v) hr₀⟩
      · simp only [mem_sdiff, mem_union, not_and, not_not]
        exact fun _ => Or.inr hr₀
    have hn : P.n s i v ≤ P.a.k := (card_le_card sdiff_subset).trans (P.size v)
    have H := Sys.pl_step I.c0 (P.a.err_bounds hi.le).1.le (P.φ0 v) (I.t1 v) (I.tφ v)
      (act_sub s i v) (act_dis s i v) (I.M0 v) (I.dl hi.le v) P.a.ε0.le (by linarith [P.a.ε1])
      (P.h0 v j) (P.hH v j) (P.φK v) P.a.η0 hη P.a.KK P.a.K'1 (I.tst v j) hT
      ((card_le_card hT).trans (P.size v)) hz
      (fun y => P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p) (I.rej_mean x v)
      (κ₁ := fun r => κ (s.ρ r) r) (κ₂ := fun r => κ (if s.ρ r = i then P.a.T else s.ρ r) r)
      (fun r => κ0 _ r) (fun r => κ0 _ r)
      (fun r hr => by
        have := (mem_act.1 (mem_inter.1 hr).2).2
        beta_reduce; rw [this]; exact κc r hr)
      (fun r => by
        beta_reduce
        split_ifs with h
        · rw [h]; exact κ3 r
        · linarith [κ0 (s.ρ r) r])
      (P.a.ξ0 _) (P.a.ξ1 _ hn) (P.a.ξr _ _ hlt)
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) H
    unfold q rat'
    congr 1
    by_cases hc : P.cut s i x v y ∧ P.cp s i x v ≤ P.a.p
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]

end Inv
end Proc
end
end Thick
