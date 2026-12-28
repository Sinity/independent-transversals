import Rounds

/-!
# Random types

Each block gets a mode and each of its rows a round. In the mode `true` the rounds of the rows are
independent, in the mode `false` they are equal. `Lst` says what is known about the lists of alive
labels, `Out` what is claimed for the law of the final word, given the lists.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section

/-- all data. `f b v` is the density of the block `v` in the mode `b`, `pm b v` its probability. -/
structure Dat (R V L J : Type*) [Fintype R] [Fintype L] extends Net R V L where
  a : Cst
  S : Sys R L
  θ : R → L → ℝ
  h : V → J → (R → L) → ℝ
  j₀ : J
  f : Bool → V → (R → L) → ℝ
  pm : Bool → V → ℝ
  pm0 : ∀ b v, 0 ≤ pm b v
  pm1 : ∀ v, pm true v + pm false v = 1
  f0 : ∀ b v y, 0 ≤ f b v y
  fK : ∀ b v y, f b v y ≤ a.K
  f1 : ∀ b v, S.E (f b v) = 1
  fη : ∀ b v y, f b v y = 0 ∨ a.η₂ ≤ f b v y
  fd : ∀ b v, Sys.Dep (univ.filter fun r => β r = v) (f b v)
  αp : ∀ r t, 0 < S.α r t
  h0 : ∀ v j y, 0 ≤ h v j y
  hH : ∀ v j y, h v j y ≤ a.H
  hd : ∀ v j, Sys.Dep (univ.filter fun r => β r = v) (h v j)
  hj : ∀ v, h v j₀ = fun _ => 1
  θ0 : ∀ r t, 0 ≤ θ r t
  θ1 : ∀ r t, θ r t ≤ 1
  size : ∀ v, (univ.filter fun r => β r = v).card ≤ a.k
  split : ∀ v, ∀ B ⊆ univ.filter (fun r => β r = v), ∀ z,
    S.M B (f true v) z = 0 ∨ a.η₁ ≤ S.M B (f true v) z
  marg : ∀ v r, β r = v → ∀ z,
    pm true v * S.M {r} (f true v) z + pm false v * S.M {r} (f false v) z ≤ 1 + a.ζ / 80
  νη : ∀ v y, pm true v * f true v y + pm false v * f false v y = 0 ∨
    a.η₂ ≤ pm true v * f true v y + pm false v * f false v y

namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Dat R V L J)

/-- density of a block -/
def ν (v : V) (y : R → L) : ℝ := P.pm true v * P.f true v y + P.pm false v * P.f false v y

/-- the process for a choice of the modes -/
def proc (m : V → Bool) : Proc R V L J where
  toNet := P.toNet
  a := P.a
  S := P.S
  φ v := P.f (m v) v
  θ := P.θ
  h := P.h
  j₀ := P.j₀
  φ0 v := P.f0 _ v
  φK v := P.fK _ v
  φ1 v := P.f1 _ v
  φη v := P.fη _ v
  αp := P.αp
  φd v := P.fd _ v
  h0 := P.h0
  hH := P.hH
  hd := P.hd
  hj := P.hj
  θ0 := P.θ0
  θ1 := P.θ1
  size := P.size

def Bl (v : V) : Finset R := univ.filter fun r => P.β r = v

/-- what is known about the lists -/
structure Lst (c : R → L → ℝ) : Prop where
  val : ∀ r t, c r t = 0 ∨ P.S.α r t * c r t = 1 / (2 * P.a.D)
  t1 : ∀ v w, P.S.Tested ∅ w c (P.Bl v) (fun _ => 1) P.a.lam
  tst : ∀ b v j w, P.S.Tested ∅ w c (P.Bl v) (fun y => P.f b v y * P.h v j y) P.a.lam
  deg : ∀ r t r', c r t ≠ 0 → ∑ t', ind (c r' t' ≠ 0 ∧ P.X r t r' t') ≤ P.a.l
  tot : ∀ r t, c r t ≠ 0 →
    ∑ r', ∑ t', ind (c r' t' ≠ 0 ∧ P.X r t r' t') ≤ (P.θ r t + P.a.ζ / 200) * P.a.D

/-- bound for `d^|T| P(x_T = z)` and similar means of one block -/
def hh (W : ℝ → ℝ) (v : V) (j : J) (T : Finset R) (z : R → L) : ℝ :=
  P.pm true v * (P.S.M T (fun y => P.f true v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
      * ∏ r ∈ T, W (P.θ r (z r))
    + P.pm false v * (P.S.M T (fun y => P.f false v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
      * 3 ^ T.card

/-- what is claimed for the law of the final word, given the lists -/
structure Out (c : R → L → ℝ) (W : ℝ → ℝ) (Γ γ : ℝ) (Λ : (R → L) → ℝ) : Prop where
  nn : ∀ z, 0 ≤ Λ z
  one : ∑ z, Λ z = 1
  alv : ∀ z, Λ z ≠ 0 → ∀ r, c r (z r) ≠ 0
  ok : ∀ z, Λ z ≠ 0 → ∀ r r', ¬ P.X r (z r) r' (z r')
  den : ∀ z, Λ z ≠ 0 → ∀ v, P.ν v z ≠ 0
  up : ∀ (B : Finset V) (j : V → J) (T : V → Finset R) (z : R → L), (∀ v, T v ⊆ P.Bl v) →
    ∑ x, Λ x * ∏ v ∈ B, (ind (∀ r ∈ T v, x r = z r) * P.h v (j v) x)
      ≤ Γ ^ B.card * ∏ v ∈ B, (P.hh W v (j v) (T v) z * ∏ r ∈ T v, P.S.α r (z r) * c r (z r))
  lo : ∀ v y, γ * (P.ν v y * ∏ r ∈ P.Bl v, P.S.α r (y r) * c r (y r))
    ≤ ∑ x, Λ x * ind (∀ r ∈ P.Bl v, x r = y r)

/-- the types -/
abbrev Ty (P : Dat R V L J) : Type _ := Bool × (R → Fin P.a.T) × Fin P.a.T

variable {P}

/-- round of a row -/
def rd (τ : P.Ty) (r : R) : ℕ := if τ.1 = true then (τ.2.1 r).val else τ.2.2.val

lemma rd_lt (τ : P.Ty) (r : R) : rd τ r < P.a.T := by
  unfold rd; split_ifs
  · exact (τ.2.1 r).2
  · exact τ.2.2.2

variable (P) in
/-- independent uniform rounds -/
def uT : Sys R (Fin P.a.T) := prodSys (fun _ _ => P.a.ε) (fun _ _ => P.a.ε0.le) fun _ => by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, P.a.hT]

variable (P) in
/-- law of the type of a block -/
def tw (v : V) (τ : P.Ty) : ℝ := P.pm τ.1 v * (P.uT.wt τ.2.1 * P.a.ε)

lemma tw0 (v : V) (τ : P.Ty) : 0 ≤ P.tw v τ :=
  mul_nonneg (P.pm0 _ _) (mul_nonneg (P.uT.wt0 _) P.a.ε0.le)

lemma sum_ε (c : ℝ) : ∑ _i : Fin P.a.T, P.a.ε * c = c := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, P.a.hT, one_mul]

/-- mean over the types -/
lemma tw_sum (v : V) {F : P.Ty → ℝ} {F1 : (R → Fin P.a.T) → ℝ} {F2 : Fin P.a.T → ℝ}
    (h1 : ∀ g i, F (true, g, i) = F1 g) (h2 : ∀ g i, F (false, g, i) = F2 i) :
    ∑ τ, P.tw v τ * F τ = P.pm true v * P.uT.E F1 + P.pm false v * ∑ i, P.a.ε * F2 i := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · rw [Fintype.sum_prod_type]
    unfold Sys.E
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have : ∀ i : Fin P.a.T, P.tw v (true, g, i) * F (true, g, i)
        = P.a.ε * (P.pm true v * (P.uT.wt g * F1 g)) := fun i => by
      rw [h1]; unfold tw; ring
    simp only [this]
    exact sum_ε _
  · rw [Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ g, P.tw v (false, g, i) * F (false, g, i)
        = P.uT.wt g * (P.pm false v * (P.a.ε * F2 i)) := fun g => by
      rw [h2]; unfold tw; ring
    simp only [this]
    rw [← sum_mul, P.uT.wt_sum, one_mul]

lemma tw1 (v : V) : ∑ τ, P.tw v τ = 1 := by
  have := tw_sum (P := P) v (F := fun _ => 1) (F1 := fun _ => 1) (F2 := fun _ => 1)
    (fun _ _ => rfl) fun _ _ => rfl
  simp only [mul_one] at this
  have h := sum_ε (P := P) 1
  simp only [mul_one] at h
  rw [this, h, P.uT.E_const, mul_one, mul_one, P.pm1]

variable (P) in
/-- the choice of all types -/
def tsys : Sys V P.Ty := prodSys P.tw tw0 tw1

omit [Fintype V] in
/-- mean of a product over rows -/
lemma _root_.Thick.Sys.E_prod {I M : Type*} [Fintype I] [Fintype M] (S : Sys I M) (A : Finset I)
    (g : I → M → ℝ) :
    S.E (fun z => ∏ i ∈ A, g i (z i)) = ∏ i ∈ A, ∑ x, S.α i x * g i x := by
  induction A using Finset.induction_on with
  | empty => simp [S.E_const]
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    rw [S.E_indep (A := {i}) (B := A) (by simpa using hi) (F := fun z => g i (z i))
      (G := fun z => ∏ i ∈ A, g i (z i)), ih, S.E_row]
    · intro z z' h; beta_reduce; rw [h i (mem_singleton_self i)]
    · intro z z' h; exact prod_congr rfl fun j hj => by rw [h j hj]

/-- the state before the first round -/
def st (w : R → L) (c : R → L → ℝ) (τ : V → P.Ty) : State R L :=
  ⟨w, fun r => rd (τ (P.β r)) r, c⟩

/-- share of a label, by the type of its block -/
def sh (P : Dat R V L J) (w : R → L) (τ : V → P.Ty) (r : R) (t : L) : ℝ :=
  P.S.M {r} (P.f (τ (P.β r)).1 (P.β r)) (update w r t) + P.a.ξ (P.Bl (P.β r)).card

/-- load of a label in the round `j` -/
def LL (P : Dat R V L J) (w : R → L) (c : R → L → ℝ) (τ : V → P.Ty) (j : ℕ) (r : R) (t : L) : ℝ :=
  ∑ r', ∑ t', ind (rd (τ (P.β r')) r' = j ∧ c r' t' ≠ 0 ∧ P.X r t r' t') * P.sh w τ r' t'

/-- a load is too large -/
def Ev (P : Dat R V L J) (w : R → L) (c : R → L → ℝ) (v : V) (τ : V → P.Ty) : Prop :=
  ∃ r ∈ P.Bl v, ∃ t, c r t ≠ 0 ∧ ∃ j ∈ range P.a.T,
    (P.θ r t + P.a.ζ / 20) * (P.a.ε * P.a.D) < P.LL w c τ j r t

omit [Fintype V] in
lemma _root_.Thick.Sys.rat_zero {S : Sys R L} {φ h : (R → L) → ℝ} (h1 : S.E φ = 1) (w : R → L)
    (Bl T : Finset R) (z : R → L) :
    S.rat ∅ w Bl φ h T z = S.M T (fun y => φ y * h y) z := by
  unfold rat
  have e : S.M ∅ φ w = S.E φ := by unfold Sys.M; simp only [piecewise_empty]
  have e2 : ∀ B : Finset R, B = ∅ → S.M (B ∪ T) (fun y => φ y * h y) (B.piecewise w z)
      / S.M B φ w = S.M T (fun y => φ y * h y) z := by
    rintro B rfl
    rw [e, h1, div_one, empty_union, piecewise_empty]
  exact e2 _ (empty_inter _)

omit [Fintype V] [Fintype L] [Fintype J] in
lemma A_zero (s : State R L) : s.A 0 = ∅ := by simp [State.A]

/-- (J1)–(J4) hold before the first round. -/
lemma inv0 {c : R → L → ℝ} (H : P.Lst c) (w : R → L) (τ : V → P.Ty) (hτ : ∀ v, ¬ P.Ev w c v τ) :
    (P.proc fun v => (τ v).1).Inv 0 (st w c τ) := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have c0 : ∀ r t, 0 ≤ c r t := fun r t => by
    rcases H.val r t with h | h
    · rw [h]
    · by_contra h'
      have := mul_neg_of_pos_of_neg (P.αp r t) (not_le.1 h')
      have : 0 < 1 / (2 * P.a.D) := by positivity
      linarith
  have e0 : P.a.err 0 = P.a.lam := by simp [Cst.err]
  have ek : ∀ θ, P.a.kap 0 θ = 1 / (2 * P.a.D) := fun θ => by simp [Cst.kap, Cst.σ]
  have hc : ∀ {r t}, c r t ≠ 0 → P.S.α r t * c r t = 1 / (2 * P.a.D) := fun h =>
    (H.val _ _).resolve_left h
  have ht : ∀ r t, c r t ≠ 0 → ∑ r', ∑ t', ind (0 ≤ (st w c τ).ρ r' ∧ c r' t' ≠ 0 ∧ P.X r t r' t')
      ≤ 2 * P.a.D := fun r t h => by
    refine le_trans (sum_le_sum fun r' _ => sum_le_sum fun t' _ => ind_mono fun h => h.2)
      ((H.tot r t h).trans (mul_le_mul_of_nonneg_right ?_ hD.le))
    linarith [P.θ1 r t, P.a.ζ1]
  refine ⟨c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t _ h; exact (hc h).ge
  · intro r t _
    change P.S.α r t * c r t ≤ P.a.kap 0 _
    rw [ek]
    by_cases h : c r t = 0
    · rw [h, mul_zero]; positivity
    · exact (hc h).le
  · intro v
    change P.S.Tested ((st w c τ).A 0) w c (P.Bl v) _ (P.a.err 0)
    rw [A_zero, e0]; exact H.t1 v w
  · intro v j
    change P.S.Tested ((st w c τ).A 0) w c (P.Bl v) _ (P.a.err 0)
    rw [A_zero, e0]; exact H.tst _ v j w
  · -- loads
    intro j r t _ hj _ h
    have e : (P.proc fun v => (τ v).1).QQ (st w c τ) 0 j r t = P.LL w c τ j r t := by
      unfold Proc.QQ LL
      refine sum_congr rfl fun r' _ => sum_congr rfl fun t' _ => ?_
      congr 1
      unfold Proc.vl Proc.n sh
      rw [A_zero, sdiff_empty]
      congr 1
      change P.S.rat ∅ w _ (P.f (τ (P.β r')).1 (P.β r')) _ _ _ = _
      rw [Sys.rat_zero (P.f1 _ _)]
      simp only [mul_one]; rfl
    rw [e]
    have e2 : (P.proc fun v => (τ v).1).a.zz 0 = P.a.ζ / 20 := by
      change P.a.zz 0 = _; simp [Cst.zz]
    rw [e2]
    by_contra h'
    exact hτ (P.β r) ⟨r, mem_filter.2 ⟨mem_univ _, rfl⟩, t, h, j, mem_range.2 hj, not_le.1 h'⟩
  · intro r t _ h
    refine le_trans (b := P.a.p * (2 * P.a.D)) ?_ (le_of_eq ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht r t h) P.a.p0)
      rw [mul_sum]
      refine sum_le_sum fun r' _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun t' _ => ?_
      rw [mul_comm P.a.p]
      refine le_of_eq (congrArg _ (ite_eq_right ?_))
      exact (rd_lt (τ (P.β r')) r').ne
    · change _ = (2 + ((0 : ℕ) : ℝ) * P.a.ε) * (P.a.p * P.a.D)
      push_cast; ring
  · intro r t r' _ h _; exact H.deg r t r' h
  · intro r t _ h; exact ht r t h
  · intro r r' h; exact absurd h (Nat.not_lt_zero _)
  · intro r r' t h; exact absurd h (Nat.not_lt_zero _)
  · intro r; exact (rd_lt _ r).le
  · intro v
    rw [A_zero, empty_inter]
    change P.S.M ∅ (P.f _ v) w ≠ 0
    have e : P.S.M ∅ (P.f (τ v).1 v) w = P.S.E (P.f (τ v).1 v) := by
      unfold Sys.M; simp only [piecewise_empty]
    rw [e, P.f1]; exact one_ne_zero
  · intro v
    by_cases h : (τ v).1 = true
    · left
      change ∀ B ⊆ P.Bl v, ∀ z, P.S.M B (P.f (τ v).1 v) z = 0 ∨ P.a.η₁ ≤ P.S.M B (P.f (τ v).1 v) z
      rw [h]; exact P.split v
    · right
      intro r hr r' hr'
      have h1 : P.β r = v := (mem_filter.1 hr).2
      have h2 : P.β r' = v := (mem_filter.1 hr').2
      change rd (τ (P.β r)) r = rd (τ (P.β r')) r'
      rw [h1, h2]
      unfold rd; rw [ite_eq_right h, ite_eq_right h]

end Dat
end
end Thick
