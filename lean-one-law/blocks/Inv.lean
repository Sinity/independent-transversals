import State

/-!
# Invariants and one round

`Proc` collects the data that do not change. `Inv` lists what holds before round `i`: (J1), (J2),
(J3), (J4) of the paper and bounds for the weights and for degrees. `step` is one round.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section

/-- the data that do not change -/
structure Proc (R V L J : Type*) [Fintype R] [Fintype L] extends Net R V L where
  a : Cst
  S : Sys R L
  φ : V → (R → L) → ℝ
  θ : R → L → ℝ
  h : V → J → (R → L) → ℝ
  j₀ : J
  φ0 : ∀ v y, 0 ≤ φ v y
  φK : ∀ v y, φ v y ≤ a.K
  φ1 : ∀ v, S.E (φ v) = 1
  φη : ∀ v y, φ v y = 0 ∨ a.η₂ ≤ φ v y
  αp : ∀ r t, 0 < S.α r t
  φd : ∀ v, Sys.Dep (univ.filter fun r => β r = v) (φ v)
  h0 : ∀ v j y, 0 ≤ h v j y
  hH : ∀ v j y, h v j y ≤ a.H
  hd : ∀ v j, Sys.Dep (univ.filter fun r => β r = v) (h v j)
  hj : ∀ v, h v j₀ = fun _ => 1
  θ0 : ∀ r t, 0 ≤ θ r t
  θ1 : ∀ r t, θ r t ≤ 1
  size : ∀ v, (univ.filter fun r => β r = v).card ≤ a.k

namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Proc R V L J)

/-- rows of a block -/
def Bl (v : V) : Finset R := univ.filter fun r => P.β r = v

/-- rows of a block that are filled in round `i` -/
def act (s : State R L) (i : ℕ) (v : V) : Finset R := univ.filter fun r => P.β r = v ∧ s.ρ r = i

/-- law of the choice of the block `v` -/
def q (s : State R L) (i : ℕ) (v : V) (y : R → L) : ℝ :=
  P.S.pl (s.A i) s.w s.c (P.Bl v) (P.act s i v) (P.φ v) y

/-- the choice `y` of the block `u` hits the label `t` of `r` -/
def hb (s : State R L) (i : ℕ) (u : V) (y : R → L) (r : R) (t : L) : Prop :=
  i ≤ s.ρ r ∧ s.c r t ≠ 0 ∧ ∃ r' ∈ P.act s i u, s.c r' (y r') ≠ 0 ∧ P.X r t r' (y r')

/-- an earlier block hits a label of the choice `y` of `v` -/
def cut (s : State R L) (i : ℕ) (x : V → R → L) (v : V) (y : R → L) : Prop :=
  ∃ r ∈ P.act s i v, ∃ u, P.rk u < P.rk v ∧ P.hb s i u (x u) r (y r)

/-- probability of this, given the earlier blocks -/
def cp (s : State R L) (i : ℕ) (x : V → R → L) (v : V) : ℝ :=
  ∑ y, P.q s i v y * ind (P.cut s i x v y)

/-- the block `v` is rejected -/
def rej (s : State R L) (i : ℕ) (x : V → R → L) (v : V) : Prop :=
  P.cut s i x v (x v) ∧ P.cp s i x v ≤ P.a.p

/-- probability that a label is not hit -/
def PN (s : State R L) (i : ℕ) (r : R) (t : L) : ℝ :=
  ∏ u, (1 - ∑ y, P.q s i u y * ind (P.hb s i u y r t))

/-- one round -/
def step (s : State R L) (i : ℕ) (x : V → R → L) : State R L where
  w r := if s.ρ r = i then x (P.β r) r else s.w r
  ρ r := if s.ρ r = i ∧ P.rej s i x (P.β r) then P.a.T else s.ρ r
  c r t := s.c r t * ind (∀ u, ¬ P.hb s i u (x u) r t) / P.PN s i r t

/-- number of rows without label -/
def n (s : State R L) (i : ℕ) (v : V) : ℕ := (P.Bl v \ s.A i).card

/-- share of the label `t` of `r` in the loads -/
def vl (s : State R L) (i : ℕ) (r : R) (t : L) : ℝ :=
  P.S.rat (s.A i) s.w (P.Bl (P.β r)) (P.φ (P.β r)) (fun _ => 1) {r} (update s.w r t)
    + P.a.ξ (P.n s i (P.β r))

/-- load of the label `t` of `r` in round `j` -/
def QQ (s : State R L) (i j : ℕ) (r : R) (t : L) : ℝ :=
  ∑ r', ∑ t', ind (s.ρ r' = j ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t') * P.vl s i r' t'

/-- left over neighbours, and a share of the others -/
def OO (s : State R L) (i : ℕ) (r : R) (t : L) : ℝ :=
  ∑ r', ∑ t', ind (i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t')
    * (if s.ρ r' = P.a.T then 1 else P.a.p)

/-- the invariants -/
structure Inv (i : ℕ) (s : State R L) : Prop where
  c0 : ∀ r t, 0 ≤ s.c r t
  clo : ∀ r t, i ≤ s.ρ r → s.c r t ≠ 0 → 1 / (2 * P.a.D) ≤ P.S.α r t * s.c r t
  chi : ∀ r t, i ≤ s.ρ r → P.S.α r t * s.c r t ≤ P.a.kap i (P.θ r t)
  t1 : ∀ v, P.S.Tested (s.A i) s.w s.c (P.Bl v) (fun _ => 1) (P.a.err i)
  tst : ∀ v j, P.S.Tested (s.A i) s.w s.c (P.Bl v) (fun y => P.φ v y * P.h v j y) (P.a.err i)
  Q : ∀ j r t, i ≤ j → j < P.a.T → i ≤ s.ρ r → s.c r t ≠ 0 →
    P.QQ s i j r t ≤ (P.θ r t + P.a.zz i) * (P.a.ε * P.a.D)
  O : ∀ r t, i ≤ s.ρ r → s.c r t ≠ 0 → P.OO s i r t ≤ (2 + i * P.a.ε) * (P.a.p * P.a.D)
  deg : ∀ r t r', i ≤ s.ρ r → s.c r t ≠ 0 → i ≤ s.ρ r' →
    ∑ t', ind (s.c r' t' ≠ 0 ∧ P.X r t r' t') ≤ P.a.l
  tot : ∀ r t, i ≤ s.ρ r → s.c r t ≠ 0 →
    ∑ r', ∑ t', ind (i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t') ≤ 2 * P.a.D
  fil : ∀ r r', s.ρ r < i → s.ρ r' < i → ¬ P.X r (s.w r) r' (s.w r')
  fal : ∀ r r' t, s.ρ r < i → i ≤ s.ρ r' → s.c r' t ≠ 0 → ¬ P.X r (s.w r) r' t
  rT : ∀ r, s.ρ r ≤ P.a.T
  pos : ∀ v, P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w ≠ 0
  mode : ∀ v, (∀ B ⊆ P.Bl v, ∀ z, P.S.M B (P.φ v) z = 0 ∨ P.a.η₁ ≤ P.S.M B (P.φ v) z) ∨
    ∀ r ∈ P.Bl v, ∀ r' ∈ P.Bl v, s.ρ r = s.ρ r'

variable {P}

lemma mem_Bl {v : V} {r : R} : r ∈ P.Bl v ↔ P.β r = v := by simp [Bl]
lemma mem_act {s : State R L} {i : ℕ} {v : V} {r : R} :
    r ∈ P.act s i v ↔ P.β r = v ∧ s.ρ r = i := by simp [act]
omit [Fintype V] [Fintype L] [Fintype J] in
lemma _root_.Thick.State.mem_A {s : State R L} {i : ℕ} {r : R} : r ∈ s.A i ↔ s.ρ r < i := by
  simp [State.A]
lemma act_sub (s : State R L) (i : ℕ) (v : V) : P.act s i v ⊆ P.Bl v := fun r hr =>
  mem_Bl.2 (mem_act.1 hr).1
lemma act_dis (s : State R L) (i : ℕ) (v : V) : Disjoint (P.act s i v) (s.A i) := by
  rw [disjoint_left]
  intro r hr h
  have := (mem_act.1 hr).2
  have := State.mem_A.1 h
  omega
lemma act_card (s : State R L) (i : ℕ) (v : V) : (P.act s i v).card ≤ P.a.k :=
  (card_le_card (act_sub s i v)).trans (P.size v)

namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s)
include I

lemma M0 (v : V) : 0 < P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w :=
  lt_of_le_of_ne (P.S.M_nonneg (P.φ0 v) _ _) (I.pos v).symm

lemma tφ (v : V) : P.S.Tested (s.A i) s.w s.c (P.Bl v) (P.φ v) (P.a.err i) := by
  have := I.tst v P.j₀
  simpa only [P.hj, mul_one] using this

/-- the density of the filled part is not small -/
lemma eta {v : V} {r : R} (hr : r ∈ P.Bl v) (hi : i ≤ s.ρ r) :
    P.a.η₁ ≤ P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w := by
  rcases I.mode v with h | h
  · exact (h _ inter_subset_right _).resolve_left (I.pos v)
  · have : s.A i ∩ P.Bl v = ∅ := by
      ext r'
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro h1 h2
      have := h r hr r' h2
      have := State.mem_A.1 h1
      omega
    rw [this]
    have e : P.S.M ∅ (P.φ v) s.w = P.S.E (P.φ v) := by
      unfold Sys.M; simp only [piecewise_empty]
    rw [e, P.φ1]; exact P.a.η1

lemma dl (hi : i ≤ P.a.T) (v : V) : (1 + P.a.err i) ^ (P.act s i v).card - 1
    ≤ P.a.ε * P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w := by
  rcases (P.act s i v).eq_empty_or_nonempty with h | ⟨r, hr⟩
  · rw [h]; simp only [card_empty, pow_zero, sub_self]
    exact mul_nonneg P.a.ε0.le (I.M0 v).le
  · exact P.a.delta hi (act_card s i v) (I.eta (act_sub s i v hr) (mem_act.1 hr).2.ge)

lemma Zb (hi : i ≤ P.a.T) (v : V) :
    (1 - P.a.ε) * P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w
      ≤ P.S.E (P.S.num (s.A i) s.w s.c (P.Bl v) (P.act s i v) (P.φ v)) ∧
    P.S.E (P.S.num (s.A i) s.w s.c (P.Bl v) (P.act s i v) (P.φ v))
      ≤ (1 + P.a.ε) * P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w ∧
    0 < P.S.E (P.S.num (s.A i) s.w s.c (P.Bl v) (P.act s i v) (P.φ v)) :=
  Sys.Z_bounds I.c0 (P.a.err_bounds hi).1.le (P.φ0 v) (I.t1 v) (I.tφ v) (act_sub s i v)
    (act_dis s i v) (I.M0 v) (I.dl hi v) P.a.ε0.le (by linarith [P.a.ε1])

lemma q0 (v : V) (y : R → L) : 0 ≤ P.q s i v y := Sys.pl_nonneg I.c0 (P.φ0 v) y

lemma q1 (hi : i ≤ P.a.T) (v : V) : ∑ y, P.q s i v y = 1 := Sys.pl_sum (I.Zb hi v).2.2.ne'

lemma q_alive {v : V} {y : R → L} (h : P.q s i v y ≠ 0) {r : R} (hr : r ∈ P.act s i v) :
    s.c r (y r) ≠ 0 := (Sys.pl_ne h).1 r hr

lemma vl0 (r : R) (t : L) : 0 ≤ P.vl s i r t :=
  add_nonneg (div_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.φ0 _ y) zero_le_one) _ _)
    (P.S.M_nonneg (P.φ0 _) _ _)) (P.a.ξ0 _)

/-- (29) of the paper -/
lemma row (hi : i ≤ P.a.T) {v : V} {r : R} (hr : r ∈ P.act s i v) (t : L) (ht : s.c r t ≠ 0) :
    ∑ y, P.q s i v y * ind (y r = t)
      ≤ (1 + 2 * P.a.ε) * P.a.kap i 1 * P.vl s i r t := by
  have hv := (mem_act.1 hr).1
  have hρ := (mem_act.1 hr).2
  have h := Sys.pl_row I.c0 (P.a.err_bounds hi).1.le (P.φ0 v) (I.t1 v) (I.tφ v) (act_sub s i v)
    (act_dis s i v) (I.M0 v) (I.dl hi v) P.a.ε0.le (by linarith [P.a.ε1]) hr
    (z := update s.w r t) (by rwa [update_self])
  rw [update_self] at h
  refine h.trans ?_
  have n1 : 0 < P.n s i v := card_pos.2 ⟨r, mem_sdiff.2 ⟨act_sub s i v hr, fun h' =>
    disjoint_left.1 (act_dis s i v) hr h'⟩⟩
  have h2 : P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (fun _ => 1) {r} (update s.w r t) + P.a.ε
      ≤ P.vl s i r t := by
    unfold vl; rw [hv]
    linarith [P.a.ε_le_ξ n1]
  have h1 := (I.chi r t hρ.ge).trans (P.a.kap_mono hi (P.θ1 r t))
  have e0 := P.a.ε0
  have v0 := I.vl0 r t
  calc _ ≤ P.S.α r t * s.c r t * (P.vl s i r t * (1 + 2 * P.a.ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by linarith))
          (mul_nonneg (P.S.α0 _ _) (I.c0 _ _))
    _ ≤ P.a.kap i 1 * (P.vl s i r t * (1 + 2 * P.a.ε)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg v0 (by linarith))
    _ = _ := by ring

/-- sum of the hit probabilities -/
lemma hits (hi : i < P.a.T) {r : R} {t : L} (hr : i ≤ s.ρ r) (ht : s.c r t ≠ 0) :
    ∑ u, ∑ y, P.q s i u y * ind (P.hb s i u y r t)
      ≤ (1 + 2 * P.a.ε) * P.a.kap i 1 * ((P.θ r t + P.a.zz i) * (P.a.ε * P.a.D)) := by
  have e0 := P.a.ε0
  have k0 := P.a.kap_nonneg hi.le 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (I.Q i r t le_rfl hi hr ht)
    (mul_nonneg (by linarith) k0))
  have h1 : ∀ u, ∑ y, P.q s i u y * ind (P.hb s i u y r t)
      ≤ ∑ r' ∈ P.act s i u, ∑ t', ind (s.c r' t' ≠ 0 ∧ P.X r t r' t')
          * ∑ y, P.q s i u y * ind (y r' = t') := fun u => by
    simp only [mul_sum]
    have : ∀ r' ∈ P.act s i u, ∑ t', ∑ y, ind (s.c r' t' ≠ 0 ∧ P.X r t r' t')
        * (P.q s i u y * ind (y r' = t'))
        = ∑ y, P.q s i u y * ind (s.c r' (y r') ≠ 0 ∧ P.X r t r' (y r')) := fun r' _ => by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single (y r')]
      · rw [ind_true (rfl : y r' = y r')]; ring
      · intro t' _ h'; rw [ind_false (Ne.symm h')]; ring
      · intro h'; exact absurd (mem_univ _) h'
    rw [sum_congr rfl this, sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (I.q0 u y)
    by_cases h : P.hb s i u y r t
    · obtain ⟨_, _, r', h2, h3⟩ := h
      refine (ind_le_one _).trans ?_
      rw [← ind_true h3]
      exact single_le_sum (f := fun r' => ind (s.c r' (y r') ≠ 0 ∧ P.X r t r' (y r')))
        (fun _ _ => ind_nonneg _) h2
    · rw [ind_false h]; exact sum_nonneg fun _ _ => ind_nonneg _
  have h2 : ∀ u, ∑ r' ∈ P.act s i u, ∑ t', ind (s.c r' t' ≠ 0 ∧ P.X r t r' t')
          * ∑ y, P.q s i u y * ind (y r' = t')
      ≤ ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t', (1 + 2 * P.a.ε) * P.a.kap i 1
          * (ind (s.ρ r' = i ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t') * P.vl s i r' t') := fun u => by
    have hs : P.act s i u ⊆ univ.filter (fun r' => P.β r' = u) := act_sub s i u
    refine le_trans (sum_le_sum fun r' hr' => sum_le_sum fun t' _ => ?_)
      (sum_le_sum_of_subset_of_nonneg hs fun r' _ _ => sum_nonneg fun t' _ => ?_)
    · by_cases h : s.c r' t' ≠ 0 ∧ P.X r t r' t'
      · rw [ind_true h, ind_true ⟨(mem_act.1 hr').2, h⟩, one_mul, one_mul]
        exact I.row hi.le hr' t' h.1
      · rw [ind_false h, zero_mul]
        exact mul_nonneg (mul_nonneg (by linarith) k0) (mul_nonneg (ind_nonneg _) (I.vl0 _ _))
    · exact mul_nonneg (mul_nonneg (by linarith) k0) (mul_nonneg (ind_nonneg _) (I.vl0 _ _))
  refine (sum_le_sum fun u _ => (h1 u).trans (h2 u)).trans_eq ?_
  rw [sum_fiberwise univ P.β]
  unfold QQ
  simp only [mul_sum]

end Inv
end Proc
end
end Thick
