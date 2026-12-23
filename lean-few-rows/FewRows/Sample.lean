module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random labels and conflicts

A weighted conflict graph has labels `V`, sorted into rows `R` of total weight `1`, and every label
is in conflict with labels of total weight at most `1 / 2`. We draw labels `y p` independently for
all places `p`. The row of the place `p` is `ρ p`, up to a random permutation of the rows. `mean`
sums a function of `y` over all permutations and all draws, so `mean 1` is the number of
permutations.

* `ConflictGraph.mean_comp`: the mean does not change if the places are permuted along the rows.
* `ConflictGraph.mean_slack_nonneg`: a nonnegative function stays nonnegative in the mean after
  multiplication by factors `1 - 2 * ∑ z, c (y x) (y z)`, if the places `z` are fresh and lie in
  different rows.
-/

@[expose] public section

open Finset

namespace FewRows

/-- Labels with weights in rows of total weight `1`. The function `c` is `1` for two labels in
conflict and `0` otherwise. Every label is in conflict with weight at most `1 / 2`. -/
structure ConflictGraph (V R : Type*) [Fintype V] [DecidableEq R] where
  row : V → R
  weight : V → ℝ
  c : V → V → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  sum_row : ∀ r, ∑ v, (if row v = r then weight v else 0) = 1
  c_eq : ∀ u v, c u v = 0 ∨ c u v = 1
  c_symm : ∀ u v, c u v = c v u
  sum_c_le : ∀ u, ∑ v, weight v * c u v ≤ 1 / 2

namespace ConflictGraph

variable {V R P : Type*} [Fintype V] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  (G : ConflictGraph V R) (ρ : P → R)

/-- The probability of `v` in row `r`. -/
noncomputable def prob (r : R) (v : V) : ℝ := if G.row v = r then G.weight v else 0

/-- The probability of the draw `y`, if the place `p` lies in the row `π (ρ p)`. -/
noncomputable def drawProb (π : Equiv.Perm R) (y : P → V) : ℝ := ∏ p, G.prob (π (ρ p)) (y p)

/-- The sum of the expectations of `f` over all permutations of the rows. -/
noncomputable def mean (f : (P → V) → ℝ) : ℝ := ∑ π, ∑ y, G.drawProb ρ π y * f y

omit [Fintype R] [Fintype P] [DecidableEq P] in
lemma prob_nonneg (r : R) (v : V) : 0 ≤ G.prob r v := by
  unfold prob; split_ifs; exacts [G.weight_nonneg v, le_rfl]

omit [Fintype R] [DecidableEq P] in
lemma drawProb_nonneg (π : Equiv.Perm R) (y : P → V) : 0 ≤ G.drawProb ρ π y :=
  prod_nonneg fun _ _ ↦ G.prob_nonneg _ _

omit [Fintype R] [Fintype P] [DecidableEq P] in
lemma sum_prob (r : R) : ∑ v, G.prob r v = 1 := G.sum_row r

lemma mean_add (f g : (P → V) → ℝ) :
    G.mean ρ (fun y ↦ f y + g y) = G.mean ρ f + G.mean ρ g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_mul_left (a : ℝ) (f : (P → V) → ℝ) :
    G.mean ρ (fun y ↦ a * f y) = a * G.mean ρ f := by
  simp only [mean, mul_sum, mul_left_comm]

variable {ρ} in
lemma mean_comp {ρ' : P → R} (σ : Equiv.Perm P) (τ : Equiv.Perm R) (h : ∀ p, ρ' (σ p) = τ (ρ p))
    (f : (P → V) → ℝ) : G.mean ρ' (fun y ↦ f (y ∘ σ)) = G.mean ρ f := by
  unfold mean
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun π ↦ ∑ y, G.drawProb ρ π y * f y]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [← (σ.arrowCongr (Equiv.refl V)).sum_comp (fun y ↦ G.drawProb ρ' π y * f (y ∘ σ))]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 1
  · unfold drawProb
    rw [← Equiv.prod_comp σ]
    simp [h]
  · congr 1; ext p; simp

omit [Fintype R] in
/-- Integrate out a fresh place `z`. -/
lemma sum_drawProb_mul_c (π : Equiv.Perm R) {x z : P} (hxz : x ≠ z) {f : (P → V) → ℝ}
    (hf : ∀ y v, f (Function.update y z v) = f y) :
    ∑ y, G.drawProb ρ π y * (f y * G.c (y x) (y z)) =
      ∑ y, G.drawProb ρ π y * (f y * ∑ v, G.prob (π (ρ z)) v * G.c (y x) v) := by
  let e : ((P → V) × V) ≃ ((P → V) × V) := Function.Involutive.toPerm
    (fun a ↦ (Function.update a.1 z a.2, a.1 z)) fun a ↦ by simp
  have key (y : P → V) (v : V) : G.drawProb ρ π (Function.update y z v) * G.prob (π (ρ z)) (y z) =
      G.drawProb ρ π y * G.prob (π (ρ z)) v := by
    have e : ∏ p ∈ univ.erase z, G.prob (π (ρ p)) (Function.update y z v p) =
        ∏ p ∈ univ.erase z, G.prob (π (ρ p)) (y p) :=
      prod_congr rfl fun p hp ↦ by rw [Function.update_of_ne (ne_of_mem_erase hp)]
    unfold drawProb
    rw [← mul_prod_erase univ (fun p ↦ G.prob (π (ρ p)) (Function.update y z v p)) (mem_univ z),
      ← mul_prod_erase univ (fun p ↦ G.prob (π (ρ p)) (y p)) (mem_univ z), e,
      Function.update_self]
    ring
  calc _ = ∑ a : (P → V) × V, G.drawProb ρ π a.1 * (f a.1 * G.c (a.1 x) (a.1 z)) *
        G.prob (π (ρ z)) a.2 := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum_prob, mul_one]
    _ = _ := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        change G.drawProb ρ π (Function.update y z v) * (f (Function.update y z v) *
          G.c (Function.update y z v x) (Function.update y z v z)) * G.prob (π (ρ z)) (y z) = _
        rw [hf, Function.update_of_ne hxz, Function.update_self]
        linear_combination (f y * G.c (y x) v) * key y v

/-- A place `x` and fresh places in different rows, for the factor `1 - 2 * ∑ z, c (y x) (y z)`. -/
abbrev Slack (P : Type*) := P × List P

/-- The factor `1 - 2 * ∑ z, c (y x) (y z)` of a slack. -/
def slackValue (s : Slack P) (y : P → V) : ℝ := 1 - 2 * (s.2.map fun z ↦ G.c (y s.1) (y z)).sum

omit [Fintype R] in
lemma sum_drawProb_mul_slackValue (π : Equiv.Perm R) {x : P} {l : List P} (hx : x ∉ l)
    {f : (P → V) → ℝ} (hf : ∀ y, ∀ z ∈ l, ∀ v, f (Function.update y z v) = f y) :
    ∑ y, G.drawProb ρ π y * (f y * G.slackValue (x, l) y) =
      ∑ y, G.drawProb ρ π y *
        (f y * (1 - 2 * (l.map fun z ↦ ∑ v, G.prob (π (ρ z)) v * G.c (y x) v).sum)) := by
  have : ∑ y, G.drawProb ρ π y * (f y * (l.map fun z ↦ G.c (y x) (y z)).sum) =
      ∑ y, G.drawProb ρ π y *
        (f y * (l.map fun z ↦ ∑ v, G.prob (π (ρ z)) v * G.c (y x) v).sum) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
      rw [ih (fun h ↦ hx (.tail _ h)) fun y w hw ↦ hf y w (.tail _ hw),
        G.sum_drawProb_mul_c ρ π (by rintro rfl; exact hx List.mem_cons_self) fun y ↦
          hf y z List.mem_cons_self]
  simp only [slackValue, mul_sub, mul_one, sum_sub_distrib]
  congr 1
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum]
  rw [this]

omit [Fintype R] [Fintype P] [DecidableEq P] in
lemma sum_map_prob_le (π : Equiv.Perm R) {l : List P} (hl : (l.map ρ).Nodup) (u : V) :
    (l.map fun z ↦ ∑ v, G.prob (π (ρ z)) v * G.c u v).sum ≤ ∑ v, G.weight v * G.c u v := by
  have hc v : 0 ≤ G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]
  calc _ = ∑ r ∈ (l.map ρ).toFinset, ∑ v, G.prob (π r) v * G.c u v := by
        rw [List.sum_toFinset _ hl, List.map_map, Function.comp_def]
    _ = ∑ v, (∑ r ∈ (l.map ρ).toFinset, G.prob (π r) v) * G.c u v := by
        rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ v, G.weight v * G.c u v := by
        refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (hc v)
        have : ∀ r, G.prob (π r) v = if r = π.symm (G.row v) then G.weight v else 0 := fun r ↦ by
          unfold prob; exact if_congr (by rw [Equiv.eq_symm_apply, eq_comm]) rfl rfl
        simp only [this, sum_ite_eq']
        split_ifs; exacts [le_rfl, G.weight_nonneg v]

/-- The slacks are usable one after the other: the fresh places of a slack lie in different rows,
are not its own place, and occur in no later slack; and its place is not fresh in a later slack. -/
def SlacksValid : List (Slack P) → Prop
  | [] => True
  | s :: S => (s.2.map ρ).Nodup ∧ s.1 ∉ s.2 ∧
      (∀ t ∈ S, s.1 ∉ t.2 ∧ ∀ z ∈ s.2, z ≠ t.1 ∧ z ∉ t.2) ∧ SlacksValid S

lemma mean_slack_nonneg {S : List (Slack P)} (hS : SlacksValid ρ S) {f : (P → V) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (fresh : ∀ s ∈ S, ∀ z ∈ s.2, ∀ y v, f (Function.update y z v) = f y) :
    0 ≤ G.mean ρ fun y ↦ f y * (S.map fun s ↦ G.slackValue s y).prod := by
  unfold mean
  refine sum_nonneg fun π _ ↦ ?_
  induction S generalizing f with
  | nil => exact sum_nonneg fun y _ ↦ mul_nonneg (G.drawProb_nonneg ρ π y) (by simpa using hf y)
  | cons s S ih =>
    obtain ⟨x, l⟩ := s
    obtain ⟨nodup, hx, sep, hS⟩ := hS
    let g y := f y * (1 - 2 * (l.map fun z ↦ ∑ v, G.prob (π (ρ z)) v * G.c (y x) v).sum)
    have hg := ih hS (f := g)
      (fun y ↦ mul_nonneg (hf y)
        (by linarith [G.sum_map_prob_le ρ π nodup (y x), G.sum_c_le (y x)]))
      fun t ht z hz y v ↦ by
        have : x ≠ z := fun h ↦ (sep t ht).1 (h ▸ hz)
        simp only [g, fresh t (.tail _ ht) z hz, Function.update_of_ne this]
    have := G.sum_drawProb_mul_slackValue ρ π hx
      (f := fun y ↦ f y * (S.map fun s ↦ G.slackValue s y).prod) fun y z hz v ↦ by
        rw [fresh _ List.mem_cons_self z hz]
        refine congrArg (f y * List.prod ·) (List.map_congr_left fun t ht ↦ ?_)
        obtain ⟨h1, h2⟩ := (sep t ht).2 z hz
        unfold slackValue
        rw [Function.update_of_ne h1.symm]
        congr 3
        exact List.map_congr_left fun w hw ↦ by
          rw [Function.update_of_ne (by rintro rfl; exact h2 hw)]
    calc 0 ≤ _ := hg
      _ = _ := sum_congr rfl fun y _ ↦ by simp only [g]; ring
      _ = _ := this.symm
      _ = _ := sum_congr rfl fun y _ ↦ by simp only [List.map_cons, List.prod_cons]; ring

end ConflictGraph

end FewRows
