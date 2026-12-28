import Inv

/-!
# One round keeps the invariants

`E1 v`, `E2 v`, `E3 v` are the bad events. If none of them occurs, then the invariants hold after the
round (`inv_step`). The bound for the probability of a rejection is `cp_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section

lemma one_sub_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have i1 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have a0 := h0 a (mem_insert_self a s)
    have a1 := h1 a (mem_insert_self a s)
    have s0 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 a1)
    nlinarith

namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Proc R V L J)

/-- test functions -/
def tf (v : V) : Option J → (R → L) → ℝ
  | .none => fun _ => 1
  | .some j => fun y => P.φ v y * P.h v j y

/-- test sum -/
def TS (c : R → L → ℝ) (r : R) (C : Finset R) (μ : (R → L) → ℝ) (z : R → L) : ℝ :=
  ∑ t, P.S.α r t * c r t * P.S.M (insert r C) μ (update z r t)

/-- a test sum changes too much -/
def E1 (s : State R L) (i : ℕ) (v : V) (x : V → R → L) : Prop :=
  ∃ r ∈ P.Bl v, i ≤ s.ρ r ∧ ∃ C ⊆ P.Bl v, r ∉ C ∧ ∃ z, Usable (s.A i) s.w s.c C z ∧ ∃ j,
    P.a.lam * P.a.ε < |P.TS (P.step s i x).c r C (P.tf v j) z - P.TS s.c r C (P.tf v j) z|

/-- new load, dead labels included -/
def QN (s : State R L) (i : ℕ) (x : V → R → L) (j : ℕ) (r : R) (t : L) : ℝ :=
  ∑ r', ∑ t', ind (s.ρ r' = j ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t') * P.vl (P.step s i x) (i + 1) r' t'

/-- a load grows too much -/
def E2 (s : State R L) (i : ℕ) (v : V) (x : V → R → L) : Prop :=
  ∃ r ∈ P.Bl v, i ≤ s.ρ r ∧ ∃ t, s.c r t ≠ 0 ∧ ∃ j ∈ Finset.Ioo i P.a.T,
    P.QQ s i j r t + P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D < P.QN s i x j r t

/-- weight of a row for the left over neighbours -/
def wo (s : State R L) (i : ℕ) (r : R) : ℝ :=
  if i ≤ s.ρ r then (if s.ρ r = P.a.T then 1 else P.a.p) else 0

def ON (s : State R L) (i : ℕ) (x : V → R → L) (r : R) (t : L) : ℝ :=
  ∑ r', ∑ t', ind (i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t') * P.wo (P.step s i x) (i + 1) r'

/-- there are too many left over neighbours -/
def E3 (s : State R L) (i : ℕ) (v : V) (x : V → R → L) : Prop :=
  ∃ r ∈ P.Bl v, i ≤ s.ρ r ∧ ∃ t, s.c r t ≠ 0 ∧
    P.OO s i r t + P.a.ε * (P.a.p * P.a.D) < P.ON s i x r t

variable {P}

omit [Fintype J] in
lemma wo0 (s : State R L) (i : ℕ) (r : R) : 0 ≤ P.wo s i r := by
  unfold wo; split_ifs <;> linarith [P.a.p0]

section
variable {i : ℕ} {s : State R L} {x : V → R → L}

lemma step_ρ (r : R) : (P.step s i x).ρ r
    = if s.ρ r = i ∧ P.rej s i x (P.β r) then P.a.T else s.ρ r := rfl

lemma step_w (r : R) : (P.step s i x).w r = if s.ρ r = i then x (P.β r) r else s.w r := rfl

lemma step_c (r : R) (t : L) : (P.step s i x).c r t
    = s.c r t * ind (∀ u, ¬ P.hb s i u (x u) r t) / P.PN s i r t := rfl

lemma old_of_new {r : R} (h : i + 1 ≤ (P.step s i x).ρ r) : i ≤ s.ρ r := by
  rw [step_ρ] at h
  split_ifs at h with h1
  · exact h1.1.ge
  · omega

lemma c_of_new {r : R} {t : L} (h : (P.step s i x).c r t ≠ 0) :
    s.c r t ≠ 0 ∧ ∀ u, ¬ P.hb s i u (x u) r t := by
  rw [step_c] at h
  refine ⟨fun h' => h (by rw [h']; simp), ?_⟩
  by_contra h'
  exact h (by rw [ind_false h']; simp)

lemma mem_A' (hi : i < P.a.T) {r : R} : r ∈ (P.step s i x).A (i + 1) ↔
    s.ρ r < i ∨ s.ρ r = i ∧ ¬ P.rej s i x (P.β r) := by
  rw [State.mem_A, step_ρ]
  split_ifs with h
  · constructor
    · intro h'; omega
    · rintro (h' | h')
      · omega
      · exact absurd h.2 h'.2
  · constructor
    · intro h'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h') with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, fun h3 => h ⟨h2, h3⟩⟩
    · rintro (h' | h') <;> omega

/-- filled rows of a rejected block -/
lemma A_rej (hi : i < P.a.T) {v : V} (h : P.rej s i x v) :
    (P.step s i x).A (i + 1) ∩ P.Bl v = s.A i ∩ P.Bl v := by
  ext r
  rw [mem_inter, mem_inter, mem_A' hi, State.mem_A, mem_Bl]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd (h2 ▸ h) h1.2
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩

/-- filled rows of a block that is not rejected -/
lemma A_not_rej (hi : i < P.a.T) {v : V} (h : ¬ P.rej s i x v) :
    (P.step s i x).A (i + 1) ∩ P.Bl v = s.A i ∩ P.Bl v ∪ P.act s i v := by
  ext r
  rw [mem_union, mem_inter, mem_inter, mem_A' hi, State.mem_A, mem_Bl, mem_act]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1.1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr ⟨h2, by rw [h1]; exact h⟩, h1⟩

/-- the labels of the filled rows after the round -/
lemma w_new {v : V} {r : R} (hr : r ∈ s.A i ∩ P.Bl v ∪ P.act s i v) :
    (P.step s i x).w r = (s.A i ∩ P.Bl v).piecewise s.w (x v) r := by
  rw [step_w]
  by_cases h : r ∈ s.A i ∩ P.Bl v
  · rw [piecewise_eq_of_mem _ _ _ h, ite_eq_right]
    have := State.mem_A.1 (mem_inter.1 h).1
    omega
  · have h' := mem_act.1 ((mem_union.1 hr).resolve_left h)
    rw [piecewise_eq_of_notMem _ _ _ h, ite_eq_left h'.2, h'.1]

lemma w_old {v : V} {r : R} (hr : r ∈ s.A i ∩ P.Bl v) : (P.step s i x).w r = s.w r := by
  rw [step_w, ite_eq_right]
  have := State.mem_A.1 (mem_inter.1 hr).1
  omega

end

namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T)
include I hi

lemma ph0 (u : V) (r : R) (t : L) : 0 ≤ ∑ y, P.q s i u y * ind (P.hb s i u y r t) :=
  sum_nonneg fun y _ => mul_nonneg (I.q0 u y) (ind_nonneg _)

lemma ph1 (u : V) (r : R) (t : L) : ∑ y, P.q s i u y * ind (P.hb s i u y r t) ≤ 1 := by
  rw [← I.q1 hi.le u]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (I.q0 u y) (ind_le_one _)

lemma PN1 (r : R) (t : L) : P.PN s i r t ≤ 1 :=
  prod_le_one₀ (fun u _ => by linarith [I.ph1 hi u r t]) fun u _ => by linarith [I.ph0 hi u r t]

lemma PN0 (r : R) (t : L) : 0 ≤ P.PN s i r t :=
  prod_nonneg fun u _ => by linarith [I.ph1 hi u r t]

lemma PN_ge {r : R} {t : L} (hr : i ≤ s.ρ r) (ht : s.c r t ≠ 0) :
    1 - 2 * P.a.ε ≤ P.PN s i r t ∧
      (P.a.σ (i + 1) / P.a.σ i) ^ (P.θ r t + P.a.ζ) ≤ P.PN s i r t := by
  have h1 := one_sub_sum_le univ (fun u _ => I.ph0 hi u r t) fun u _ => I.ph1 hi u r t
  have h2 := I.hits hi hr ht
  have h3 := P.a.hit_bound hi (P.θ0 r t) (P.θ1 r t)
  change _ ≤ P.PN s i r t at h1
  constructor
  · linarith [h3.1]
  · linarith [h3.2]

lemma PN_pos {r : R} {t : L} (hr : i ≤ s.ρ r) (ht : s.c r t ≠ 0) : 0 < P.PN s i r t := by
  linarith [(I.PN_ge hi hr ht).1, P.a.ε1]

variable {x : V → R → L}

lemma c0' (r : R) (t : L) : 0 ≤ (P.step s i x).c r t := by
  rw [step_c]
  exact div_nonneg (mul_nonneg (I.c0 r t) (ind_nonneg _)) (I.PN0 hi r t)

/-- weight of the labels that are hit -/
lemma hit_mass {r : R} (hr : i ≤ s.ρ r) {g : L → ℝ} (g0 : ∀ t, 0 ≤ g t) {u : ℝ}
    (h : |∑ t, P.S.α r t * (P.step s i x).c r t * g t - ∑ t, P.S.α r t * s.c r t * g t| ≤ u) :
    ∑ t, P.S.α r t * s.c r t * g t * ind (∃ u, P.hb s i u (x u) r t)
      ≤ 2 * P.a.ε * ∑ t, P.S.α r t * s.c r t * g t + u := by
  have e0 := P.a.ε0
  have e1 := P.a.ε1
  have h1 : ∀ t, (1 - 2 * P.a.ε) * (P.S.α r t * (P.step s i x).c r t * g t)
      ≤ P.S.α r t * s.c r t * g t
        - P.S.α r t * s.c r t * g t * ind (∃ u, P.hb s i u (x u) r t) := fun t => by
    have a0 := P.S.α0 r t
    by_cases ht : s.c r t = 0
    · rw [step_c, ht]; simp
    · have hP := (I.PN_ge hi hr ht).1
      have hP' := I.PN_pos hi hr ht
      by_cases hh : ∃ u, P.hb s i u (x u) r t
      · have : ¬ ∀ u, ¬ P.hb s i u (x u) r t := by push Not; exact hh
        rw [step_c, ind_true hh, ind_false this]; simp
      · have : ∀ u, ¬ P.hb s i u (x u) r t := by push Not at hh; exact hh
        rw [step_c, ind_false hh, ind_true this, mul_one, mul_zero, sub_zero]
        have h2 : (1 - 2 * P.a.ε) * (s.c r t / P.PN s i r t) ≤ s.c r t := by
          rw [mul_div_assoc', div_le_iff₀ hP', mul_comm]
          exact mul_le_mul_of_nonneg_left hP (I.c0 r t)
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg a0 (g0 t))
        linarith
  have h2 := sum_le_sum fun t (_ : t ∈ univ) => h1 t
  rw [← mul_sum, sum_sub_distrib] at h2
  have h3 := (abs_le.1 h).1
  have u0 : 0 ≤ u := (abs_nonneg _).trans h
  have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - 2 * P.a.ε)
  nlinarith

/-- **Probability of a rejection.** -/
lemma cp_le {v : V} (h : ¬ P.E1 s i v x) : P.cp s i x v ≤ P.a.p := by
  have e0 := P.a.ε0
  have e1 := P.a.ε1
  have l0 := P.a.lam0
  have l1 := P.a.lam_le
  have l2 := P.a.lam_le'
  set m := P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w with hm
  have m0 : 0 < m := I.M0 v
  -- one row
  have row : ∀ r ∈ P.act s i v, ∑ y, P.q s i v y * ind (∃ u, P.hb s i u (x u) r (y r))
      ≤ 13 * P.a.ε := by
    intro r hr
    have hrB := act_sub s i v hr
    have hρ := (mem_act.1 hr).2
    have hrA : r ∉ s.A i := disjoint_left.1 (act_dis s i v) hr
    have hη := I.eta hrB hρ.ge
    have uw : Usable (s.A i) s.w s.c (s.A i ∩ P.Bl v) s.w := fun r' h' =>
      ⟨fun _ => rfl, fun h2 => absurd (mem_inter.1 h').1 h2⟩
    have inc : ∀ j, |P.TS (P.step s i x).c r (s.A i ∩ P.Bl v) (P.tf v j) s.w
        - P.TS s.c r (s.A i ∩ P.Bl v) (P.tf v j) s.w| ≤ P.a.lam * P.a.ε := fun j => by
      by_contra h'
      exact h ⟨r, hrB, hρ.ge, _, inter_subset_right, fun h2 => hrA (mem_inter.1 h2).1, s.w, uw, j,
        not_le.1 h'⟩
    have T1 := (abs_le.1 (I.tφ v r hrB hrA _ inter_subset_right
      (fun h2 => hrA (mem_inter.1 h2).1) s.w uw)).2
    have T0 := (abs_le.1 ((I.t1 v).row hrB hrA)).2
    have er := (P.a.err_bounds hi.le).2
    let g : L → ℝ := fun t => P.S.M (insert r (s.A i ∩ P.Bl v)) (P.φ v) (update s.w r t)
    have g0 : ∀ t, 0 ≤ g t := fun t => P.S.M_nonneg (P.φ0 v) _ _
    have H1 := I.hit_mass hi hρ.ge (x := x) g0 (u := P.a.lam * P.a.ε) (by
      have := inc (some P.j₀)
      simpa only [TS, tf, P.hj, mul_one] using this)
    have H0 := I.hit_mass hi hρ.ge (x := x) (g := fun _ => 1) (fun _ => zero_le_one)
      (u := P.a.lam * P.a.ε) (by
        have := inc Option.none
        simpa only [TS, tf, M_const] using this)
    simp only [mul_one] at H0
    -- the probabilities of the labels
    have a1 : ∑ y, P.q s i v y * ind (∃ u, P.hb s i u (x u) r (y r))
        = ∑ t, ind (∃ u, P.hb s i u (x u) r t) * ∑ y, P.q s i v y * ind (y r = t) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single (y r)]
      · rw [ind_true (rfl : y r = y r)]; ring
      · intro t' _ h'; rw [ind_false (Ne.symm h')]; ring
      · intro h'; exact absurd (mem_univ _) h'
    have a2 : ∀ t, ind (∃ u, P.hb s i u (x u) r t) * ∑ y, P.q s i v y * ind (y r = t)
        ≤ (1 + 2 * P.a.ε) * (P.S.α r t * s.c r t * g t * ind (∃ u, P.hb s i u (x u) r t) / m
          + P.a.ε * (P.S.α r t * s.c r t * ind (∃ u, P.hb s i u (x u) r t))) := fun t => by
      by_cases ht : ∃ u, P.hb s i u (x u) r t
      · have hc : s.c r t ≠ 0 := by obtain ⟨u, hu⟩ := ht; exact hu.2.1
        rw [ind_true ht, one_mul]
        have h := Sys.pl_row I.c0 (P.a.err_bounds hi.le).1.le (P.φ0 v) (I.t1 v) (I.tφ v)
          (act_sub s i v) (act_dis s i v) (I.M0 v) (I.dl hi.le v) e0.le (by linarith) hr
          (z := update s.w r t) (by rwa [update_self])
        rw [update_self] at h
        refine h.trans (le_of_eq ?_)
        have : P.S.rat (s.A i) s.w (P.Bl v) (P.φ v) (fun _ => 1) {r} (update s.w r t)
            = g t / m := by
          unfold rat
          simp only [mul_one]
          congr 1
          have e : s.A i ∩ P.Bl v ∪ {r} = insert r (s.A i ∩ P.Bl v) := by
            ext; simp only [mem_union, mem_singleton, mem_insert]; tauto
          rw [e]
          refine P.S.M_congr _ _ fun r' h' => ?_
          by_cases h2 : r' ∈ s.A i ∩ P.Bl v
          · rw [piecewise_eq_of_mem _ _ _ h2, update_of_ne]
            rintro rfl; exact hrA (mem_inter.1 h2).1
          · rw [piecewise_eq_of_notMem _ _ _ h2]
        rw [this]; ring
      · rw [ind_false ht]; simp
    rw [a1]
    refine (sum_le_sum fun t _ => a2 t).trans ?_
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum]
    have b1 : (∑ t, P.S.α r t * s.c r t * g t * ind (∃ u, P.hb s i u (x u) r t)) / m
        ≤ 5 * P.a.ε := by
      rw [div_le_iff₀ m0]
      refine H1.trans ?_
      have t1 : ∑ t, P.S.α r t * s.c r t * g t ≤ m + 2 * P.a.lam := by linarith
      have t2 : P.a.lam ≤ m * P.a.ε / 4 := l1.trans (by
        have := mul_le_mul_of_nonneg_right hη e0.le
        linarith)
      have t3 : P.a.lam ≤ m := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left t1 e0.le, mul_le_mul_of_nonneg_right t3 e0.le]
    have b0 : ∑ t, P.S.α r t * s.c r t * ind (∃ u, P.hb s i u (x u) r t) ≤ 5 * P.a.ε := by
      refine H0.trans ?_
      nlinarith
    have b2 := mul_le_mul_of_nonneg_left b0 e0.le
    refine (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by linarith)).trans ?_
    nlinarith [mul_nonneg e0.le e0.le, mul_nonneg (mul_nonneg e0.le e0.le) e0.le]
  -- all rows
  unfold cp
  calc _ ≤ ∑ y, P.q s i v y * ∑ r ∈ P.act s i v, ind (∃ u, P.hb s i u (x u) r (y r)) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (I.q0 v y)
        by_cases hc : P.cut s i x v y
        · obtain ⟨r, hr, u, _, hu⟩ := hc
          refine (ind_le_one _).trans ?_
          rw [← ind_true (⟨u, hu⟩ : ∃ u, P.hb s i u (x u) r (y r))]
          exact single_le_sum (f := fun r => ind (∃ u, P.hb s i u (x u) r (y r)))
            (fun _ _ => ind_nonneg _) hr
        · rw [ind_false hc]; exact sum_nonneg fun _ _ => ind_nonneg _
    _ = ∑ r ∈ P.act s i v, ∑ y, P.q s i v y * ind (∃ u, P.hb s i u (x u) r (y r)) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ _r ∈ P.act s i v, 13 * P.a.ε := sum_le_sum row
    _ = (P.act s i v).card * (13 * P.a.ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ P.a.k * (13 * P.a.ε) := by
        have : ((P.act s i v).card : ℝ) ≤ P.a.k := by exact_mod_cast act_card s i v
        exact mul_le_mul_of_nonneg_right this (by linarith)
    _ = _ := by rw [P.a.pp]; ring

end Inv
end Proc
end
end Thick
