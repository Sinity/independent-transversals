import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Independent samples in rows grown by adjoining leaves.
A test asks for the choice in a given row to belong to a set of mass at least one.
The induction preserves all old tests as well as adding new tests.
-/
namespace ForestSampling
open Finset
open scoped Classical
noncomputable section

def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind, hp, h hp]
  · simp [ind, hp]
    split <;> norm_num

/-- Finite nonnegative weights. Normalization is needed for sampling, not for masses. -/
structure Weights (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ x, 0 ≤ w x

variable {α β : Type} [Fintype α] [Fintype β]

def Weights.avg (W : Weights α) (f : α → ℝ) : ℝ := ∑ x, W.w x * f x

def Weights.mass (W : Weights α) (S : α → Prop) : ℝ := W.avg fun x => ind (S x)

lemma Weights.mono (W : Weights α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    W.avg f ≤ W.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (W.pos x)

lemma Weights.mono_mass (W : Weights α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    W.mass P ≤ W.mass Q := W.mono fun x => ind_mono (h x)

lemma Weights.add (W : Weights α) (f g : α → ℝ) :
    W.avg (fun x => f x + g x) = W.avg f + W.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma Weights.scale (W : Weights α) (a : ℝ) (f : α → ℝ) :
    W.avg (fun x => a * f x) = a * W.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

lemma Weights.swap (W : Weights α) (M : Weights β) (f : α → β → ℝ) :
    W.avg (fun x => M.avg (fun y => f x y)) =
    M.avg (fun y => W.avg (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

def Weights.prod (W : Weights α) (M : Weights β) : Weights (α × β) where
  w z := W.w z.1 * M.w z.2
  pos z := mul_nonneg (W.pos z.1) (M.pos z.2)

lemma Weights.prod_avg (W : Weights α) (M : Weights β) (f : α × β → ℝ) :
    (W.prod M).avg f = W.avg (fun x => M.avg (fun y => f (x,y))) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- A distribution on sets of available choices, equipped with allowed tests. -/
structure Stage where
  Ω : Type
  [finite : Fintype Ω]
  X : Type
  law : Weights Ω
  norm : law.avg (fun _ => 1) = 1
  ok : Ω → X → Prop
  test : (X → Prop) → Prop

attribute [instance] Stage.finite

def Stage.hit (s : Stage) (T : s.X → Prop) := s.law.mass fun ω => ∃ x, s.ok ω x ∧ T x
def Stage.win (s : Stage) := s.law.mass fun ω => ∃ x, s.ok ω x

/-- Hit bounds from the chords on [0,1] and [1,2]. -/
structure Row where
  s : Stage
  [labels : Fintype s.X]
  μ : Weights s.X
  total : μ.avg (fun _ => 1) = 2
  q : ℝ
  b : ℝ
  b0 : 0 ≤ b
  bq : b ≤ q
  low : ∀ T, μ.mass T ≤ 1 → q * μ.mass T ≤ s.hit T
  high : ∀ T, 1 ≤ μ.mass T → b + (q - b) * μ.mass T ≤ s.hit T

attribute [instance] Row.labels

lemma Row.unit (r : Row) (T : r.s.X → Prop) (h : 1 ≤ r.μ.mass T) :
    r.q ≤ r.s.hit T := by
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr r.bq)
  linarith [r.high T h]

/-- If T has mass at least one, its normalized mass is a lower bound on
the relative chance of hitting any U within T. -/
lemma Row.restrict_hit (r : Row) (T U : r.s.X → Prop) (hT : 1 ≤ r.μ.mass T)
    (hU : ∀ v, U v → T v) : r.q * r.μ.mass U ≤ r.μ.mass T * r.s.hit U := by
  have hq := r.b0.trans r.bq
  rcases le_total (r.μ.mass U) 1 with h|h
  · have hn : 0 ≤ r.s.hit U := by
      unfold Stage.hit Weights.mass Weights.avg
      exact sum_nonneg fun x _ => mul_nonneg (r.s.law.pos x) (ind_nonneg _)
    exact (r.low U h).trans (le_mul_of_one_le_left hn hT)
  · rw [mul_comm r.q]
    exact mul_le_mul (r.μ.mono_mass hU) (r.unit U h) hq (by linarith)

variable (s : Stage) (r : Row) (R : s.X → r.s.X → Prop)

/-- The restrictions on a new row and on its parent each leave mass at least one.
The second condition uses the already recorded tests on old choices. -/
structure Link : Prop where
  forward : ∀ x, 1 ≤ r.μ.mass (R x)
  backward : ∀ y, s.test (fun x => R x y)

/-- Keep a compatible pair, with independently sampled availability. -/
def grow : Stage where
  Ω := s.Ω × r.s.Ω
  X := s.X × r.s.X
  law := s.law.prod r.s.law
  norm := by rw [Weights.prod_avg]; simp only [r.s.norm, s.norm]
  ok ω x := s.ok ω.1 x.1 ∧ r.s.ok ω.2 x.2 ∧ R x.1 x.2
  test U := (∃ T, s.test T ∧ U = fun z => T z.1) ∨
            (∃ T, 1 ≤ r.μ.mass T ∧ U = fun z => T z.2)

structure Good (Q B : ℝ) : Prop where
  win : 2 * Q - B ≤ s.win
  hit : ∀ T, s.test T → Q ≤ s.hit T

def extend (U : s.X × r.s.X → Prop) (ω : s.Ω) (y : r.s.X) : Prop :=
  ∃ x, s.ok ω x ∧ R x y ∧ U (x,y)

lemma expose (U : s.X × r.s.X → Prop) :
    (grow s r R).hit U = s.law.avg (fun ω => r.s.hit (extend s r R U ω)) := by
  change (s.law.prod r.s.law).avg (fun ω =>
    ind (∃ z : s.X × r.s.X, (s.ok ω.1 z.1 ∧ r.s.ok ω.2 z.2 ∧ R z.1 z.2) ∧ U z)) = _
  rw [Weights.prod_avg]
  congr 1
  funext ω
  unfold Stage.hit Weights.mass
  congr 1
  funext ξ
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,hu⟩
    exact ⟨y,hy,x,hx,hxy,hu⟩
  · rintro ⟨y,hy,x,hx,hxy,hu⟩
    exact ⟨(x,y),⟨hx,hy,hxy⟩,hu⟩

variable {s r R} {Q B : ℝ}

/-- Count available extensions in the opposite order, one leaf label at a time. -/
lemma mean_mass (g : Good s Q B) (h : Link s r R) (T : r.s.X → Prop) :
    Q * r.μ.mass T ≤ s.law.avg (fun ω =>
      r.μ.mass (extend s r R (fun z => T z.2) ω)) := by
  unfold Weights.mass
  rw [Weights.swap, ← Weights.scale]
  apply Weights.mono
  intro y
  by_cases ht : T y
  · simpa [extend, ht, ind, Stage.hit, Weights.mass] using g.hit _ (h.backward y)
  · simp [extend, ht, ind, Weights.avg]

lemma grow_win (g : Good s Q B) (h : Link s r R) :
    2 * (Q * r.q) - B * r.b ≤ (grow s r R).win := by
  have hw : (grow s r R).win = (grow s r R).hit (fun _ => True) := by
    simp [Stage.win, Stage.hit]
  rw [hw]
  refine le_trans ?_ (expose s r R (fun _ => True)).ge
  let U := extend s r R (fun _ => True)
  have hm : Q * 2 ≤ s.law.avg (fun ω => r.μ.mass (U ω)) := by
    have := mean_mass g h (fun _ => True)
    simpa only [U, Weights.mass, ind, ite_true, r.total] using this
  have hc : s.law.avg (fun ω => r.b * ind (∃ x, s.ok ω x) +
        (r.q - r.b) * r.μ.mass (U ω)) ≤ s.law.avg (fun ω => r.s.hit (U ω)) := by
    apply Weights.mono
    intro ω
    by_cases ha : ∃ x, s.ok ω x
    · simp only [ind, ite_eq_left ha, mul_one]
      obtain ⟨x,hx⟩ := ha
      exact r.high _ ((h.forward x).trans
        (r.μ.mono_mass fun y hy => ⟨x,hx,hy,trivial⟩))
    · have hnot : ∀ x, ¬s.ok ω x := not_exists.mp ha
      simp [ind, U, extend, hnot, Stage.hit, Weights.mass, Weights.avg]
  rw [Weights.add, Weights.scale, Weights.scale] at hc
  have h1 := mul_le_mul_of_nonneg_left g.win r.b0
  have h2 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr r.bq)
  unfold Stage.win Weights.mass at h1
  exact le_trans (by linarith only [h1,h2]) hc

lemma grow_test (g : Good s Q B) (h : Link s r R) :
    Good (grow s r R) (Q * r.q) (B * r.b) := by
  refine ⟨grow_win g h, ?_⟩
  intro U hu
  rcases hu with ⟨T,ht,rfl⟩ | ⟨T,ht,rfl⟩
  · rw [expose, mul_comm Q]
    refine (mul_le_mul_of_nonneg_left (g.hit T ht) (r.b0.trans r.bq)).trans ?_
    unfold Stage.hit Weights.mass
    rw [← Weights.scale]
    apply Weights.mono
    intro ω
    by_cases ha : ∃ x, s.ok ω x ∧ T x
    · rw [ind, ite_eq_left ha, mul_one]
      obtain ⟨x,hx,hT⟩ := ha
      exact r.unit _ ((h.forward x).trans
        (r.μ.mono_mass fun y hy => ⟨x,hx,hy,hT⟩))
    · rw [ind, ite_eq_right ha, mul_zero]
      exact sum_nonneg fun ξ _ => mul_nonneg (r.s.law.pos ξ) (ind_nonneg _)
  · rw [expose]
    apply le_of_mul_le_mul_left _ (show 0 < r.μ.mass T by linarith)
    have hm := mul_le_mul_of_nonneg_left (mean_mass g h T) (r.b0.trans r.bq)
    rw [show r.μ.mass T * (Q * r.q) = r.q * (Q * r.μ.mass T) by ring]
    refine hm.trans ?_
    rw [← Weights.scale, ← Weights.scale]
    apply Weights.mono
    intro ω
    exact r.restrict_hit T _ ht fun y hy => by obtain ⟨_,_,_,hty⟩ := hy; exact hty

def emptyStage : Stage where
  Ω := Unit
  X := Unit
  law := ⟨fun _ => 1, fun _ => zero_le_one⟩
  norm := by simp [Weights.avg]
  ok _ _ := True
  test T := ∀ x, T x

/-- An empty system followed by any number of admissible leaf additions. -/
inductive Forest : Stage → ℝ → ℝ → Prop
  | empty : Forest emptyStage 1 1
  | leaf {u : Stage} {v : Row} {L : u.X → v.s.X → Prop} {a b : ℝ} :
      Forest u a b → Link u v L → Forest (grow u v L) (a * v.q) (b * v.b)

theorem forest_bound (f : Forest s Q B) :
    2 * Q - B ≤ s.win ∧ ∀ T, s.test T → Q ≤ s.hit T := by
  suffices g : Good s Q B from ⟨g.win, g.hit⟩
  induction f with
  | empty =>
    constructor
    · change 2 * (1:ℝ) - 1 ≤ ∑ _ω : Unit, (1:ℝ) * ind (∃ _x : Unit, True)
      norm_num [ind]
    · intro T ht
      have ha : T () := ht ()
      change (1:ℝ) ≤ ∑ _ω : Unit, (1:ℝ) * ind (∃ x : Unit, True ∧ T x)
      have ht' : ∃ x : Unit, True ∧ T x := ⟨(), trivial, ha⟩
      simp only [ind, ite_eq_left ht', mul_one]
      simp
  | leaf _ h ih => exact grow_test ih h

#print axioms ForestSampling.forest_bound
end
end ForestSampling
