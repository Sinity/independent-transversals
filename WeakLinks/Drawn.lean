module

public import WeakLinks.ClosedWalks
public import WeakLinks.Clean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sample drawn from the laws of the blocks

We take `m` independent draws from the law of every block. They form a sample in the sense of
`Sample`. The weight of a choice is the inverse of its density, cut off at `1 / e`. So the average
weight of a selection from the sample is at most the number of independent transversals, divided by
`(2 d) ^ n` (`expect_weight_le`).
-/

@[expose] public noncomputable section

namespace ProductLaw

open Finset hiding expect
open scoped Classical

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {α : I → Type*} [∀ c, Fintype (α c)]
  {w : ∀ c, α c → ℝ}

/-- Some of the coordinates are again independent, with their own laws. -/
theorem expect_comp (hw : IsLaws w) (e : J → I) (he : Function.Injective e)
    (f : (∀ j, α (e j)) → ℝ) :
    expect w (fun x ↦ f fun j ↦ x (e j)) = expect (fun j ↦ w (e j)) f := by
  have h1 : ∀ x : ∀ c, α c, f (fun j ↦ x (e j)) =
      ∑ y : ∀ j, α (e j), f y * ∏ j, if x (e j) = y j then 1 else 0 := fun x ↦ by
    have h2 : ∀ y : ∀ j, α (e j), (∏ j, if x (e j) = y j then (1 : ℝ) else 0) =
        if (fun j ↦ x (e j)) = y then 1 else 0 := fun y ↦ by
      by_cases h : (fun j ↦ x (e j)) = y
      · rw [ite_eq_left h]
        exact prod_eq_one fun j _ ↦ ite_eq_left (congrFun h j)
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        rw [ite_eq_right h]
        exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
    simp only [h2, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [h1]
  rw [expect_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [expect_const_mul, expect_prod hw univ (fun j ↦ {e j})
    (fun i _ j _ hne ↦ disjoint_singleton.mpr (he.ne hne))
    (fun j x ↦ if x (e j) = y j then 1 else 0)
    (fun j _ x x' h ↦ by simp only [h (e j) (mem_singleton_self _)]), mul_comm]
  refine congrArg (· * f y) (prod_congr rfl fun j _ ↦ ?_)
  rw [expect_apply hw (e j) fun a ↦ if a = y j then 1 else 0]
  simp

theorem expect_swap {β : J → Type*} [∀ c, Fintype (β c)] (v : ∀ c, β c → ℝ)
    (f : (∀ c, α c) → (∀ c, β c) → ℝ) :
    expect w (fun x ↦ expect v (f x)) = expect v fun y ↦ expect w fun x ↦ f x y := by
  unfold expect
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

/-- One of the independent copies of every coordinate. -/
theorem expect_select {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {A : β → Type*} [∀ c, Fintype (A c)] {v : ∀ c, A c → ℝ} (hv : IsLaws v) (s : β → κ)
    (f : (∀ c, A c) → ℝ) :
    expect (fun c : β × κ ↦ v c.1) (fun x ↦ f fun c ↦ x (c, s c)) = expect v f :=
  expect_comp (α := fun c : β × κ ↦ A c.1) (w := fun c ↦ v c.1)
    ⟨fun c ↦ hv.nonneg c.1, fun c ↦ hv.sum_eq c.1⟩ (fun c ↦ (c, s c))
    (fun _ _ h ↦ congrArg Prod.fst h) f

end ProductLaw

namespace WeakLinks

open Finset hiding expect
open Real ProductLaw
open scoped Classical

variable {R B : Type} [Fintype R] [Fintype B] {d m k : ℕ} {G : SimpleGraph (R × Fin (2 * d))}
  {b : R → B} {F δ e : ℝ} {ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

/-- The logarithm of the weight of a choice in the block `β`. -/
def logWeight (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ) (e : ℝ) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : ℝ :=
  -log (max ((2 * d) ^ Fintype.card {r // b r = β} * ν β y) e)

/-- The share of the neighbours of a label outside its block. -/
def theta (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (v : R × Fin (2 * d)) : ℝ :=
  outside G b v / d

/-- The sum of these shares over the labels of a choice. -/
def choiceLoad (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : ℝ :=
  ∑ r : {r // b r = β}, theta G b (r.1, y r)

/-- The sample formed by the draws `x`. -/
def drawn (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
    (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ) (e : ℝ)
    (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) : Sample B (R × Fin m) m where
  home p := (b p.1, p.2)
  graph := sampleGraph G b x
  u c := logWeight ν e c.1 (x c)
  θ p := theta G b (label b x p)

/-- A choice without conflicts. -/
def Proper (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : Prop :=
  ∀ r s : {r // b r = β}, r ≠ s → ¬G.Adj (r.1, y r) (s.1, y s)

/-- The choices of all blocks together. -/
def glue (b : R → B) (y : ∀ β, {r // b r = β} → Fin (2 * d)) (r : R) : Fin (2 * d) :=
  y (b r) ⟨r, rfl⟩

omit [Fintype R] [Fintype B] in
theorem glue_apply (y : ∀ β, {r // b r = β} → Fin (2 * d)) {β : B} (r : {r // b r = β}) :
    glue b y r = y β r := by
  obtain ⟨r, rfl⟩ := r
  rfl

omit [Fintype R] [Fintype B] in
theorem glue_injective : Function.Injective (glue b (d := d)) := fun y y' h ↦
  funext fun β ↦ funext fun r ↦ by rw [← glue_apply y r, ← glue_apply y' r, h]

omit [Fintype B] in
theorem mul_exp_logWeight_le (hd : 0 < d) (he : 0 < e) (β : B) (y : {r // b r = β} → Fin (2 * d)) :
    ν β y * exp (logWeight ν e β y) ≤ 1 / (2 * d) ^ Fintype.card {r // b r = β} := by
  have hd' : (0 : ℝ) < (2 * d) ^ Fintype.card {r // b r = β} := by positivity
  rw [logWeight, exp_neg, exp_log (he.trans_le (le_max_right _ _)), ← div_eq_mul_inv,
    div_le_div_iff₀ (he.trans_le (le_max_right _ _)) hd', one_mul, mul_comm]
  exact le_max_left _ _

/-- No two of the chosen labels are adjacent. -/
def Independent (G : SimpleGraph (R × Fin (2 * d))) (z : R → Fin (2 * d)) : Prop :=
  ∀ r s, r ≠ s → ¬G.Adj (r, z r) (s, z s)

/-- The weight of one choice for every block. -/
def choiceWeight (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
    (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ) (e : ℝ)
    (y : ∀ β, {r // b r = β} → Fin (2 * d)) : ℝ :=
  if Independent G (glue b y) then exp (∑ β, logWeight ν e β (y β)) else 0

theorem choiceWeight_nonneg (y : ∀ β, {r // b r = β} → Fin (2 * d)) :
    0 ≤ choiceWeight G b ν e y := by
  unfold choiceWeight
  split_ifs
  exacts [(exp_pos _).le, le_rfl]

omit [Fintype B] in
theorem isLaws_uniform (hm : 0 < m) : IsLaws (Sample.uniform B m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
  · unfold Sample.uniform
    positivity
  · simp [Sample.uniform, hm']

omit [Fintype R] [Fintype B] in
/-- A valid selection from proper draws gives an independent transversal. -/
theorem independent_glue {x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)}
    (hx : ∀ c, Proper G b c.1 (x c)) {s : B → Fin m}
    (hs : ∀ r r', b r ≠ b r' → ¬G.Adj (r, x (b r, s (b r)) ⟨r, rfl⟩)
      (r', x (b r', s (b r')) ⟨r', rfl⟩)) :
    Independent G (glue b fun β ↦ x (β, s β)) := by
  intro r r' hne hadj
  by_cases hb : b r = b r'
  · have h1 : glue b (fun β ↦ x (β, s β)) r' = x (b r, s (b r)) ⟨r', hb.symm⟩ :=
      glue_apply (fun β ↦ x (β, s β)) (⟨r', hb.symm⟩ : {q // b q = b r})
    rw [h1] at hadj
    exact hx (b r, s (b r)) ⟨r, rfl⟩ ⟨r', hb.symm⟩ (fun h ↦ hne (congrArg Subtype.val h)) hadj
  · exact hs r r' hb hadj

theorem weight_drawn_le (hm : 0 < m) (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) :
    (if ∀ c, Proper G b c.1 (x c) then (drawn G b ν e x).weight univ fun _ ↦ 1 else 0) ≤
      expect (Sample.uniform B m) fun s ↦ choiceWeight G b ν e fun β ↦ x (β, s β) := by
  have hunif := isLaws_uniform (B := B) hm
  split_ifs with hx
  swap
  · exact expect_nonneg hunif fun s ↦ choiceWeight_nonneg _
  refine expect_mono hunif fun s ↦ ?_
  split_ifs with hs
  swap
  · exact choiceWeight_nonneg _
  have h1 : Independent G (glue b fun β ↦ x (β, s β)) := independent_glue hx fun r r' hb hadj ↦
    hs.2 (r, s (b r)) (r', s (b r')) ⟨mem_univ _, rfl⟩ ⟨mem_univ _, rfl⟩ ⟨hb, hadj⟩
  rw [choiceWeight, ite_eq_left h1]
  exact le_rfl

theorem expect_choiceWeight_le (hd : 0 < d) (he : 0 < e)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) :
    expect ν (choiceWeight G b ν e) ≤ count G / (2 * d) ^ Fintype.card R := by
  have hcard : ∏ β, (1 / (2 * d) ^ Fintype.card {r // b r = β} : ℝ) =
      1 / (2 * d) ^ Fintype.card R := by
    rw [prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv b)]
  have h1 : ∀ y, (∏ β, ν β (y β)) * choiceWeight G b ν e y ≤
      if Independent G (glue b y) then (1 / (2 * d) ^ Fintype.card R : ℝ) else 0 := fun y ↦ by
    unfold choiceWeight
    split_ifs
    · rw [exp_sum, ← prod_mul_distrib, ← hcard]
      exact prod_le_prod₀ (fun β _ ↦ mul_nonneg ((hν β).nonneg _) (exp_pos _).le)
        fun β _ ↦ mul_exp_logWeight_le hd he β (y β)
    · rw [mul_zero]
  refine (sum_le_sum fun y _ ↦ h1 y).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [count, ← card_image_of_injective _ (glue_injective (b := b) (d := d)),
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite _)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hz)
  exact (mem_filter.mp hy).2

/-- **The average weight** of the sample, restricted to proper draws. -/
theorem expect_weight_le (hd : 0 < d) (hm : 0 < m) (he : 0 < e)
    (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) :
    expect (fun c : B × Fin m ↦ ν c.1) (fun x ↦ if ∀ c, Proper G b c.1 (x c) then
      (drawn G b ν e x).weight univ fun _ ↦ 1 else 0) ≤
      count G / (2 * d) ^ Fintype.card R := by
  have hw := isLaws (m := m) hν
  have hunif := isLaws_uniform (B := B) hm
  refine (expect_mono hw fun x ↦ weight_drawn_le hm x).trans ?_
  have marginal : ∀ s : B → Fin m, expect (fun c : B × Fin m ↦ ν c.1)
      (fun x ↦ choiceWeight G b ν e fun β ↦ x (β, s β)) = expect ν (choiceWeight G b ν e) :=
    fun s ↦ expect_select ⟨fun β ↦ (hν β).nonneg, fun β ↦ (hν β).sum_eq⟩ s (choiceWeight G b ν e)
  rw [expect_swap, funext marginal, expect_const hunif]
  exact expect_choiceWeight_le hd he hν

end WeakLinks
