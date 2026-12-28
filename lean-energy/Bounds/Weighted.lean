-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weighted projection bounds by local kernel tests. Test vectors include
the row probabilities. A transition is a conditional probability table. -/
namespace Weighted
noncomputable section
open Finset
open scoped Classical

abbrev Mat (X : Type) := X → X → ℝ
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def q (r : X → ℝ) (K : Mat X) := ∑ x, ∑ y, r x * r y * K x y
def J : Mat X := fun _ _ => 1
def D (p w : X → ℝ) : Mat X :=
  fun x y => if x = y then w x / (2 * p x) else 0
def push (F : X → Y → ℝ) (K : Mat Y) : Mat X :=
  fun x y => ∑ i, ∑ j, F x i * F y j * K i j

inductive Test : (Mat X → ℝ) → Prop
  | rank (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) : Test (q r)
  | add {T U} : Test T → Test U → Test (fun K => T K + U K)
  | scale {T} (a : ℝ) : 0 ≤ a → Test T → Test (fun K => a * T K)

theorem testSum (T : I → Mat X → ℝ) (h : ∀ i, Test (T i)) :
    Test (fun K => ∑ i, T i K) := by
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    simpa using Test.scale 0 le_rfl (Test.rank (X := X) (fun _ => 0) (by simp))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i) ih

theorem swap4 (f : X → X → Y → Y → ℝ) :
    (∑ x, ∑ y, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]

theorem q_push (r : X → ℝ) (F : X → Y → ℝ) (K : Mat Y) :
    q r (push F K) = q (fun i => ∑ x, r x * F x i) K := by
  simp only [q, push, sum_mul]
  simp only [mul_sum, sum_mul]
  rw [swap4]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

theorem Test.pull {T : Mat X → ℝ} (h : Test T) {F : X → Y → ℝ}
    (hf : ∀ x i, 0 ≤ F x i) : Test (fun K => T (push F K)) := by
  induction h with
  | rank r hr =>
    simp only [q_push]
    exact .rank _ fun i => sum_nonneg fun x _ => mul_nonneg (hr x) (hf x i)
  | add _ _ h g => exact .add h g
  | scale a ha _ h => exact .scale a ha h

def Gram (R : Mat X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (v : I → X → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i x, 0 ≤ v i x) ∧ ∀ x y, R x y = ∑ i, a i * (v i x * v i y)

theorem Test.schur {T : Mat X → ℝ} (h : Test T) {R : Mat X} (g : Gram R) :
    Test (fun K => T (R * K)) := by
  obtain ⟨I, inst, a, v, ha, hv, eq⟩ := g
  induction h with
  | rank r hr =>
    have e (K : Mat X) : q r (R * K) = ∑ i, a i * q (fun x => r x * v i x) K := by
      simp only [q, Pi.mul_apply, eq, sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro x _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro y _
      apply sum_congr rfl; intro i _
      ring
    simp only [e]
    exact testSum _ fun i => .scale _ (ha i) (.rank _ fun x => mul_nonneg (hr x) (hv i x))
  | add _ _ h g => exact .add h g
  | scale a ha _ h => exact .scale a ha h

theorem Test.mix {T : Mat X → ℝ} (h : Test T) {K A B : Mat X} {t : ℝ}
    (e : ∀ r : X → ℝ, (∀ x, 0 ≤ r x) →
      q r K ≤ t * q r A + (1-t) * q r B) :
    T K ≤ t * T A + (1-t) * T B := by
  induction h with
  | rank r hr => exact e r hr
  | add _ _ h g => linarith
  | scale a ha _ h => nlinarith [mul_le_mul_of_nonneg_left h ha]

omit [Fintype X] in
theorem push_one {F : X → Y → ℝ} (h : ∀ x, ∑ i, F x i = 1) : push F J = J := by
  funext x y
  simp only [push, J, mul_one, ← mul_sum, h]

theorem diagTest (t : X → ℝ) (ht : ∀ x, 0 ≤ t x) :
    Test (fun K => ∑ x, t x * K x x) := by
  apply testSum (fun x K => t x * K x x)
  intro x
  apply Test.scale _ (ht x)
  have e : (fun K : Mat X => K x x) = q (fun y => if y = x then 1 else 0) := by
    funext K
    simp [q, ite_mul]
  rw [e]
  exact .rank _ (by intro y; split <;> simp)

omit [Fintype X] in
theorem gramJ : Gram (J : Mat X) := by
  exact ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, by simp, by simp, by simp [J]⟩

theorem gramD {p w : X → ℝ} (hp : ∀ x, 0 < p x) (hw : ∀ x, 0 ≤ w x) :
    Gram (D p w) := by
  refine ⟨X, inferInstance, fun x => w x / (2 * p x),
    fun i x => if i = x then 1 else 0,
    fun x => div_nonneg (hw x) (mul_pos (by norm_num) (hp x)).le, ?_, ?_⟩
  · intro i x; dsimp; split <;> simp
  · intro x y; by_cases h : x = y
    · subst y; simp [D, mul_ite]
    · simp [D, h, Ne.symm h, mul_ite]

omit [Fintype X] in
theorem Gram.mul {R K : Mat X} (hr : Gram R) (hk : Gram K) : Gram (R * K) := by
  obtain ⟨A, ia, a, v, ha, hv, ea⟩ := hr
  obtain ⟨B, ib, b, u, hb, hu, eb⟩ := hk
  refine ⟨A × B, inferInstance, fun i => a i.1 * b i.2,
    fun i x => v i.1 x * u i.2 x, fun i => mul_nonneg (ha _) (hb _),
    fun i x => mul_nonneg (hv _ _) (hu _ _), ?_⟩
  intro x y
  simp only [Pi.mul_apply, ea, eb, Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

omit [Fintype X] in
theorem Gram.up {K : Mat Y} (hk : Gram K) {F : X → Y → ℝ} (hf : ∀ x i, 0 ≤ F x i) :
    Gram (push F K) := by
  obtain ⟨A, ia, a, v, ha, hv, ea⟩ := hk
  refine ⟨A, ia, a, fun i x => ∑ y, F x y * v i y, ha,
    fun i x => sum_nonneg fun y _ => mul_nonneg (hf _ _) (hv _ _), ?_⟩
  intro x y
  simp only [push, ea, sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

abbrev ClassOf (X : Type) := (X → ℝ) → Prop

def Bound (p : X → ℝ) (B : ClassOf X) (K : Mat X) : Prop :=
  ∀ (T : Mat X → ℝ), Test T → ∀ b : ℝ, T J ≤ b →
    (∀ w, B w → T (D p w) ≤ b) → T K ≤ b

/-- A is the remaining allowance. B is the final allowance. -/
def Safe (p : X → ℝ) (A B : ClassOf X) (R : Mat X) : Prop :=
  ∀ w, A w → ∀ (T : Mat X → ℝ), Test T → ∀ b : ℝ,
    (∀ z, B z → T (D p z) ≤ b) → T (D p w * R) ≤ b

theorem start (p : X → ℝ) (B : ClassOf X) :
    Gram (J : Mat X) ∧ Bound p B J ∧ Safe p B B J := by
  refine ⟨gramJ, fun _ _ _ h _ => h, ?_⟩
  intro w hw T _ b h
  change T (D p w * 1) ≤ b
  rw [mul_one]
  exact h w hw

variable {p : X → ℝ} {s : Y → ℝ} {A A' B : ClassOf X} {C : ClassOf Y}
  {F : X → Y → ℝ} {R : Mat X} {K : Mat Y}

def Transfer (p : X → ℝ) (s : Y → ℝ) (A : ClassOf X) (C : ClassOf Y)
    (F : X → Y → ℝ) : Prop :=
  ∀ z, C z → ∃ t : ℝ, ∃ w, A w ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ r : X → ℝ, (∀ x, 0 ≤ r x) →
      q r (push F (D s z)) ≤ t * q r (D p w) + (1-t) * q r J

theorem hidden (hf : ∀ x i, 0 ≤ F x i) (h1 : ∀ x, ∑ i, F x i = 1)
    (tr : Transfer p s A C F) (gr : Gram R) (hr : Bound p B R)
    (safe : Safe p A B R) (child : Bound s C K) :
    Bound p B (R * push F K) := by
  intro T ht b hj hd
  have rest := hr T ht b hj hd
  have one : T (R * J) ≤ b := by change T (R * 1) ≤ b; rwa [mul_one]
  apply child _ ((ht.schur gr).pull hf) b
  · simpa only [push_one h1] using one
  · intro z hz
    obtain ⟨t, w, hw, h0, hle, e⟩ := tr z hz
    have d := safe w hw T ht b hd
    rw [mul_comm] at d
    refine le_trans ((ht.schur gr).mix e) ?_
    change t * T (R * D p w) + (1-t) * T (R * J) ≤ b
    nlinarith [mul_le_mul_of_nonneg_left d h0,
      mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hle)]

theorem extend (hp : ∀ x, 0 < p x) (ha : ∀ w, A' w → ∀ x, 0 ≤ w x)
    (inc : ∀ w, A' w → A w) (hf : ∀ x i, 0 ≤ F x i) (h1 : ∀ x, ∑ i, F x i = 1)
    (localBound : ∀ w, A' w → ∀ z, C z → A (fun x => w x * push F (D s z) x x))
    (gr : Gram R) (safe : Safe p A B R) (child : Bound s C K) :
    Safe p A' B (R * push F K) := by
  intro w hw T ht b hd
  rw [← mul_assoc]
  apply child _ ((ht.schur ((gramD hp (ha w hw)).mul gr)).pull hf) b
  · rw [push_one h1]
    change T (D p w * R * 1) ≤ b
    rw [mul_one]
    exact safe w (inc w hw) T ht b hd
  · intro z hz
    have e : D p w * R * push F (D s z) =
        D p (fun x => w x * push F (D s z) x x) * R := by
      funext x y
      simp only [Pi.mul_apply, D]
      split
      · subst y; ring
      · ring
    change T (D p w * R * push F (D s z)) ≤ b
    rw [e]
    exact safe _ (localBound w hw z hz) T ht b hd

theorem q_diag (hp : ∀ x, 0 < p x) (w : X → ℝ) (R : Mat X) :
    q p (D p w * R) = (∑ x, p x * w x * R x x) / 2 := by
  simp only [q, D, Pi.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, sum_div]
  apply sum_congr rfl
  intro x _
  have := hp x
  field_simp

theorem record (safe : Safe p A B R) (unit : A 1) :
    Bound p B (D p 1 * R) :=
  fun T ht b _ hd => safe 1 unit T ht b hd

theorem root (hp : ∀ x, 0 < p x) (safe : Safe p A B R) (unit : A 1)
    (mean : ∀ z, B z → ∑ x, p x * z x ≤ 1) :
    q p (D p 1 * R) ≤ 1/2 := by
  apply safe 1 unit _ (.rank p fun x => (hp x).le)
  intro z hz
  have e := q_diag hp z (1 : Mat X)
  rw [mul_one] at e
  simp only [Pi.one_apply, mul_one] at e
  rw [e]
  linarith [mean z hz]

/-- Profile test for a fixed exterior R and a new conditional kernel L. -/
theorem profile {L : Mat X} (hp : ∀ x, 0 < p x) (gr : Gram R)
    (old : q p R ≤ 1/2) (new : Bound p B L)
    (budget : ∀ w, B w → ∑ x, p x * w x * R x x ≤ 1) :
    q p (R * L) ≤ 1/2 := by
  apply new _ ((Test.rank p fun x => (hp x).le).schur gr)
  · change q p (R * 1) ≤ 1/2; rwa [mul_one]
  · intro w hw
    rw [mul_comm, q_diag hp]
    linarith [budget w hw]

def overlap (a : I → ℝ) (v : X → I → ℝ) : Mat X :=
  fun x y => ∑ i, a i * (v x i * v y i)

/-- a,b are the reciprocal product masses on the two recorded alphabets.
No normalization assumptions are required for the identity. -/
theorem join_hidden (p : X → ℝ) (a : I → ℝ) (b : Y → ℝ)
    (v : X → I → ℝ) (u : X → Y → ℝ) :
    (∑ i, ∑ j, a i * b j * (∑ x, p x * v x i * u x j)^2) =
      q p (overlap a v * overlap b u) := by
  simp only [q, overlap, Pi.mul_apply, sq, sum_mul]
  simp only [mul_sum]
  have swap (f : I → Y → X → X → ℝ) :
      (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  rw [swap]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem join_recorded (hp : ∀ x, 0 < p x) (a : I → ℝ) (b : Y → ℝ)
    (v : X → I → ℝ) (u : X → Y → ℝ) :
    (∑ x, ∑ i, ∑ j, a i * b j * (p x * v x i * u x j)^2 / (2 * p x)) =
      (∑ x, p x * overlap a v x x * overlap b u x x) / 2 := by
  simp only [overlap, sq]
  simp only [mul_sum, sum_mul, sum_div]
  apply sum_congr rfl; intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  have := hp x
  field_simp

/-- Equivalent to the cap w ≤ 1/(1-l/2) for 0 ≤ l ≤ 1/2. -/
def Adm (p l : X → ℝ) : ClassOf X := fun w =>
  (∀ x, 0 ≤ w x) ∧ (∀ x, w x * (1 - l x / 2) ≤ 1) ∧ (∑ x, p x * w x) ≤ 1

def Fits (l : X → ℝ) := ∀ x, 0 ≤ l x ∧ l x ≤ 1/2

theorem mono {l u : X → ℝ} (h : ∀ x, l x ≤ u x) {w} (hw : Adm p l w) :
    Adm p u w := by
  refine ⟨hw.1, fun x => ?_, hw.2.2⟩
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [h x]) (hw.1 x)) (hw.2.1 x)

theorem unitAdm (h : ∑ x, p x = 1) : Adm p 0 1 := by
  simp [Adm, h]

structure Node (p l : X → ℝ) (R : Mat X) : Prop where
  gram : Gram R
  bound : Bound p (Adm p l) R
  safe : ∀ v, Fits v → Fits (v + l) → Safe p (Adm p v) (Adm p (v + l)) R

theorem empty : Node p 0 J := by
  refine ⟨gramJ, (start p _).2.1, fun v _ _ => ?_⟩
  rw [add_zero]
  exact (start p _).2.2

variable {l u : X → ℝ}

theorem Node.attach (n : Node p l R) (hp : ∀ x, 0 < p x)
    (hl : Fits l) (hu : Fits u) (ht : Fits (u + l))
    (hf : ∀ x i, 0 ≤ F x i) (h1 : ∀ x, ∑ i, F x i = 1)
    (g : Gram K) (child : Bound s C K) (tr : Transfer p s (Adm p u) C F)
    (point : ∀ z, C z → ∀ x, 0 ≤ push F (D s z) x x ∧
      push F (D s z) x x * (1 - u x / 2) ≤ 1)
    (mean : ∀ z, C z → ∀ w, Adm p (fun x => 1/2 - u x) w →
      ∑ x, p x * (w x * push F (D s z) x x) ≤ 1) :
    Node p (u + l) (R * push F K) := by
  refine ⟨n.gram.mul (g.up hf), ?_, ?_⟩
  · apply hidden hf h1 tr n.gram _ (n.safe u hu ht) child
    intro T ht' b hj hd
    exact n.bound T ht' b hj fun w hw =>
      hd w (mono (fun x => le_add_of_nonneg_left (hu x).1) hw)
  intro v hv htotal
  rw [← add_assoc] at htotal ⊢
  have fit : Fits (v + u) := by
    intro x
    have e := (htotal x).2
    simp only [Pi.add_apply] at e ⊢
    constructor <;> linarith [(hv x).1, (hu x).1, (hl x).1]
  refine extend (A := Adm p (v + u)) (A' := Adm p v) hp (fun _ hw => hw.1)
    (fun _ hw => mono (fun x => le_add_of_nonneg_right (hu x).1) hw)
    hf h1 ?_ n.gram (n.safe _ fit htotal) child
  intro w hw z hz
  have le (x : X) : v x ≤ 1/2 - u x := le_sub_iff_add_le.mpr (fit x).2
  refine ⟨fun x => mul_nonneg (hw.1 x) (point z hz x).1, ?_,
    mean z hz w (mono le hw)⟩
  intro x
  have a := hw.2.1 x
  have b := (point z hz x).2
  have c := mul_nonneg (hw.1 x) (point z hz x).1
  have d : 0 ≤ 1 - u x / 2 := by linarith [(hu x).2]
  simp only [Pi.add_apply]
  calc
    _ ≤ w x * push F (D s z) x x * ((1 - v x / 2) * (1 - u x / 2)) := by
      apply mul_le_mul_of_nonneg_left _ c
      nlinarith [mul_nonneg (hv x).1 (hu x).1]
    _ = (w x * (1 - v x / 2)) * (push F (D s z) x x * (1 - u x / 2)) := by ring
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right a (mul_nonneg (point z hz x).1 d)]

theorem Node.finish (n : Node p l R) (hp : ∀ x, 0 < p x) (h : ∑ x, p x = 1)
    (hl : Fits l) : Gram (D p 1 * R) ∧ Bound p (Adm p l) (D p 1 * R) ∧
      q p (D p 1 * R) ≤ 1/2 := by
  have s0 := n.safe 0 (by intro x; norm_num) (by rwa [zero_add])
  rw [zero_add] at s0
  exact ⟨(gramD hp (by simp)).mul n.gram, record s0 (unitAdm h),
    root hp s0 (unitAdm h) fun _ hw => hw.2.2⟩

/-- The same budget controls both ways to treat the shared row. -/
theorem Node.join {L : Mat X} (n : Node p l L) (hp : ∀ x, 0 < p x)
    (h : ∑ x, p x = 1) (hl : Fits l) (gr : Gram R)
    (budget : ∀ w, Adm p l w → ∑ x, p x * w x * R x x ≤ 1) :
    (q p R ≤ 1/2 → q p (R * L) ≤ 1/2) ∧ q p (D p 1 * (R * L)) ≤ 1/2 := by
  refine ⟨fun old => profile hp gr old n.bound budget, ?_⟩
  have s0 := n.safe 0 (by intro x; norm_num) (by rwa [zero_add])
  rw [zero_add] at s0
  rw [show D p 1 * (R * L) = R * (D p 1 * L) by rw [mul_left_comm]]
  apply s0 1 (unitAdm h) _ ((Test.rank p fun x => (hp x).le).schur gr)
  intro w hw
  rw [mul_comm, q_diag hp]
  linarith [budget w hw]

omit [Fintype X] in
theorem Gram.nonneg {M : Mat X} (g : Gram M) (x y : X) : 0 ≤ M x y := by
  obtain ⟨I, inst, a, v, ha, hv, e⟩ := g
  rw [e]
  exact sum_nonneg fun i _ => mul_nonneg (ha i) (mul_nonneg (hv i x) (hv i y))

/-- The diagonal of the actual branch product obeys both inequalities. -/
theorem Node.diagonal (n : Node p l R) (hp : ∀ x, 0 < p x)
    (h : ∑ x, p x = 1) (hl : Fits l) : Adm p l (fun x => R x x) := by
  have s0 := n.safe 0 (by intro x; norm_num) (by rwa [zero_add])
  rw [zero_add] at s0
  have bound (t : X → ℝ) (ht : ∀ x, 0 ≤ t x) (b : ℝ)
      (hb : ∀ w, Adm p l w → ∑ x, t x * w x ≤ b) :
      ∑ x, t x * R x x ≤ b := by
    let a (x : X) := 2 * p x * t x
    have ha (x : X) : 0 ≤ a x :=
      mul_nonneg (mul_pos (by norm_num) (hp x)).le (ht x)
    have e (w : X → ℝ) (M : Mat X) :
        (∑ x, a x * (D p w * M) x x) = ∑ x, t x * w x * M x x := by
      apply sum_congr rfl
      intro x _
      simp only [a, Pi.mul_apply, D, ite_true]
      have := hp x
      field_simp
    have hd (w) (hw : Adm p l w) : ∑ x, a x * D p w x x ≤ b := by
      have eq := e w 1
      simp only [mul_one, Pi.one_apply] at eq
      rw [eq]
      exact hb w hw
    have res : ∑ x, a x * (D p 1 * R) x x ≤ b :=
      s0 1 (unitAdm h) _ (diagTest a ha) b hd
    rw [e] at res
    simpa only [Pi.one_apply, mul_one] using res
  refine ⟨fun x => n.gram.nonneg x x, ?_, bound p (fun x => (hp x).le) 1
    (fun _ hw => hw.2.2)⟩
  intro i
  have ht (x : X) : 0 ≤ (if x = i then 1 - l i / 2 else 0) := by
    split
    · linarith [(hl i).2]
    · exact le_rfl
  have res := bound _ ht 1 (by
    intro w hw
    simpa [ite_mul, mul_comm] using hw.2.1 i)
  simpa [ite_mul, mul_comm] using res

#check @Node.diagonal

#check @Node.join

/-- The first record saves exactly a half, including for a deterministic row. -/
theorem first_record (hp : ∀ x, 0 < p x) (h : ∑ x, p x = 1) :
    q p (D p 1 * J) = 1/2 := by
  rw [q_diag hp]
  simp [J, h]

example : q (fun _ : Unit => 1) J = 1 := by simp [q, J]
example : q (fun _ : Unit => 1) (D (fun _ => 1) 1 * J) = 1/2 :=
  first_record (by simp) (by simp)

#check @Node.attach
#check @Node.finish
#check @profile
#check @join_hidden
#check @join_recorded

/-- Pointwise projection with a distinguished block. Incorporate each
input mass in its factor and the joint sign mass in the first factor.
All kernel densities here are relative to mass-two products. -/
theorem envelope {S : Type} [Fintype S] [DecidableEq I]
    (k : X → (I → Y) → S → ℝ) (g : X → (I → Y) → S → I → ℝ)
    (m : X → ℝ) (H : I → Y → ℝ)
    (hk : ∀ x y s, 0 ≤ k x y s) (hg : ∀ x y s i, 0 ≤ g x y s i)
    (hm : ∀ x, 0 ≤ m x) (hH : ∀ i y, 0 ≤ H i y)
    (fair : ∀ x y, ∑ s, k x y s = m x)
    (cap : ∀ x y s i, g x y s i ≤ H i (y i))
    (avg : ∀ i, ∑ j, H i j ≤ 1) :
    (∑ x, ∑ y, ∑ s, k x y s * ∏ i, g x y s i) ≤ ∑ x, m x := by
  apply sum_le_sum
  intro x _
  calc
    _ ≤ ∑ y : I → Y, ∑ s, k x y s * ∏ i, H i (y i) := by
      refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun i _ => hg x y s i) (fun i _ => cap x y s i)) (hk x y s)
    _ = m x * ∏ i, ∑ j, H i j := by
      rw [Fintype.prod_sum (κ := fun _ : I => Y) H, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, fair]
    _ ≤ m x := by
      have e : (∏ i, ∑ j, H i j) ≤ ∏ _i : I, (1 : ℝ) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hH i j) (fun i _ => avg i)
      simpa using mul_le_mul_of_nonneg_left e (hm x)

/-- A density bound by the projected density passes its collision bound
to the whole mask. The map can forget arbitrary coordinates. -/
theorem project_score (p a : X → ℝ) (b : Y → ℝ) (f : X → Y) (P : Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (marginal : ∀ y, ∑ x, (if f x = y then p x else 0) = P y)
    (dom : ∀ x, a x * p x ≤ b (f x) * P (f x)) :
    ∑ x, a x * p x ^ 2 ≤ ∑ y, b y * P y ^ 2 := by
  calc
    _ ≤ ∑ x, p x * (b (f x) * P (f x)) := by
      apply sum_le_sum
      intro x _
      nlinarith [mul_le_mul_of_nonneg_left (dom x) (hp x)]
    _ = ∑ x, ∑ y, (if f x = y then p x else 0) * (b y * P y) := by
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, marginal]
      ring

#check @envelope
#check @project_score

end
end Weighted

#print axioms Weighted.testSum
#print axioms Weighted.swap4
#print axioms Weighted.q_push
#print axioms Weighted.Test.pull
#print axioms Weighted.Test.schur
#print axioms Weighted.Test.mix
#print axioms Weighted.push_one
#print axioms Weighted.diagTest
#print axioms Weighted.gramJ
#print axioms Weighted.gramD
#print axioms Weighted.Gram.mul
#print axioms Weighted.Gram.up
#print axioms Weighted.start
#print axioms Weighted.hidden
#print axioms Weighted.extend
#print axioms Weighted.q_diag
#print axioms Weighted.record
#print axioms Weighted.root
#print axioms Weighted.profile
#print axioms Weighted.join_hidden
#print axioms Weighted.join_recorded
#print axioms Weighted.mono
#print axioms Weighted.unitAdm
#print axioms Weighted.empty
#print axioms Weighted.Node.attach
#print axioms Weighted.Node.finish
#print axioms Weighted.Node.join
#print axioms Weighted.Gram.nonneg
#print axioms Weighted.Node.diagonal
#print axioms Weighted.first_record
#print axioms Weighted.envelope
#print axioms Weighted.project_score
