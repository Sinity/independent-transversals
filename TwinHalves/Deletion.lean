module

public import TwinHalves.Split
import TwinHalves.Kernel
import DenseLinks.RestWeight
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Deleting a row: the weights

Let `y m` be the weighted count of the choices in the rows other than `M` that avoid the neighbours
of the label `m` of `M`. We put `l m = - log (y m)` and let `a` be the mean of `l` over the half
`A`. After the deletion a label `v` near `A` with the tag `m` gets the weight of `v` times
`exp (- (a - l m)⁺)`, and any other label loses a factor `exp ((l m - a)⁺)`, to the power of twice
the mass of `m`, for each neighbour `m` in the other half. One global factor, which we put on the
row `M`, makes up for the loss of the geometric means.

With these weights the weighted count of the new graph is at most twice the geometric mean of `y`.
So the bound for the new graph gives the bound for the old one, with one more factor `2`.
-/

public section

namespace DenseLinks.MeasuredGraph

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R] {G : MeasuredGraph R V} {M : R}
  {A : Set V}

open scoped Classical in
/-- The logarithm of the factor that a label with neighbours in the half outside `A` loses. -/
private noncomputable def loss (G : MeasuredGraph R V) (M : R) (A : Set V) (l : V → ℝ) (a : ℝ)
    (r : R) (v : V) : ℝ :=
  ∑ m, G.outer M A m * max (l m - a) 0 * if G.adj M m r v then 1 else 0

open scoped Classical in
/-- The logarithms of the weights after the deletion of the row `M`. -/
private noncomputable def splitLogWeight (G : MeasuredGraph R V) (M : R) (A : Set V)
    (u : R → V → ℝ) (l : V → ℝ) (a : ℝ) (r : R) (b : V × V) : ℝ :=
  if r = M then (∑ m, G.outer M A m * max (a - l m) 0 + ∑ m, G.outer M A m * max (l m - a) 0) / 2
    else if G.Near M A r b.2 then u r b.2 - max (a - l b.1) 0 else u r b.2 - G.loss M A l a r b.2

omit [DecidableEq R] in
private theorem loss_nonneg (l : V → ℝ) (a : ℝ) (r : R) (v : V) : 0 ≤ G.loss M A l a r v :=
  sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (G.outer_nonneg M A m) (le_max_right _ _))
    (by split_ifs <;> norm_num)

/-- The geometric means do not decrease. -/
private theorem le_sum_splitLogWeight (h : G.IsRemovable M A) (u : R → V → ℝ) (l : V → ℝ)
    (a : ℝ) : ∑ r, ∑ v, G.mass r v * u r v - ∑ m, G.mass M m * u M m
      ≤ ∑ r, ∑ b, G.splitMass M A r b * G.splitLogWeight M A u l a r b := by
  classical
  set p := ∑ m, G.outer M A m * max (a - l m) 0 with hp
  set q := ∑ m, G.outer M A m * max (l m - a) 0 with hq
  have hp0 : 0 ≤ p := sum_nonneg fun m _ ↦ mul_nonneg (G.outer_nonneg M A m) (le_max_right _ _)
  have hr : ∀ r, ∑ v, G.mass r v * u r v - (if r = M then ∑ m, G.mass M m * u M m else 0)
      + (if r = M then (p + q) / 2 else 0)
      - ((∑ v, G.mass r v * (if G.Near M A r v then 1 else 0)) * p
        + ∑ v, G.mass r v * G.loss M A l a r v)
      ≤ ∑ b, G.splitMass M A r b * G.splitLogWeight M A u l a r b := by
    intro r
    have h1 : 0 ≤ (∑ v, G.mass r v * (if G.Near M A r v then 1 else 0)) * p :=
      mul_nonneg (sum_nonneg fun v _ ↦ mul_nonneg (G.mass_nonneg r v)
        (by split_ifs <;> norm_num)) hp0
    have h2 : 0 ≤ ∑ v, G.mass r v * G.loss M A l a r v :=
      sum_nonneg fun v _ ↦ mul_nonneg (G.mass_nonneg r v) (loss_nonneg l a r v)
    by_cases hrM : r = M
    · subst hrM
      have h3 : ∑ b, G.splitMass r A r b * G.splitLogWeight r A u l a r b = (p + q) / 2 := by
        simp only [splitLogWeight, ite_true, ← hp, ← hq]
        have := sum_splitMass_snd h.half r fun _ ↦ (p + q) / 2
        rw [this, ← sum_mul, G.sum_mass, one_mul]
      rw [h3, ite_eq_left rfl, ite_eq_left rfl]
      linarith
    · have h3 : ∑ b, G.splitMass M A r b * G.splitLogWeight M A u l a r b
          = ∑ v, G.mass r v * (u r v - if G.Near M A r v then p else G.loss M A l a r v) := by
        have := sum_splitMass (G := G) (M := M) (A := A) r fun m v ↦
          if G.Near M A r v then u r v - max (a - l m) 0 else u r v - G.loss M A l a r v
        simp only [splitLogWeight, ite_eq_right hrM]
        rw [this]
        refine sum_congr rfl fun v _ ↦ ?_
        congr 1
        split_ifs
        · simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_outer h.half, one_mul, hp]
        · rw [← sum_mul, G.sum_mass, one_mul]
      rw [h3, ite_eq_right hrM, ite_eq_right hrM, sub_zero, add_zero, sum_mul, ← sum_add_distrib,
        ← sum_sub_distrib]
      refine sum_le_sum fun v _ ↦ ?_
      have hv := G.mass_nonneg r v
      have hl := mul_nonneg hv (loss_nonneg (G := G) (M := M) (A := A) l a r v)
      split_ifs <;> nlinarith
  have hloss : ∑ r, ∑ v, G.mass r v * G.loss M A l a r v ≤ q / 2 := by
    calc _ = ∑ m, G.outer M A m * max (l m - a) 0 * ∑ r, G.nbrMass M m r := by
          simp only [loss, nbrMass, mul_sum]
          refine (sum_congr rfl fun r _ ↦ sum_comm).trans (sum_comm.trans ?_)
          exact sum_congr rfl fun m _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun v _ ↦ by ring
      _ ≤ ∑ m, G.outer M A m * max (l m - a) 0 * (1 / 2) := by
          refine sum_le_sum fun m _ ↦ ?_
          have h0 := mul_nonneg (G.outer_nonneg M A m) (le_max_right (l m - a) 0)
          by_cases hm : G.outer M A m = 0
          · simp [hm]
          · exact mul_le_mul_of_nonneg_left (G.sum_nbr_le M m (mass_pos_of_outer_ne hm).1) h0
      _ = q / 2 := by rw [← sum_mul, hq]; ring
  have hsum := sum_le_sum fun r (_ : r ∈ univ) ↦ hr r
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_ite_eq', mem_univ, ite_true] at hsum
  have := mul_le_mul_of_nonneg_right h.near_le hp0
  linarith

open scoped Classical in
/-- The weight of a choice of labels in the rows other than `M`. -/
private noncomputable def rest (G : MeasuredGraph R V) (M : R) (u : R → V → ℝ) (x : R → V) : ℝ :=
  if ∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s) then
    Real.exp (∑ r, if r = M then 0 else u r (x r)) else 0

private theorem rest_nonneg (u : R → V → ℝ) (x : R → V) : 0 ≤ G.rest M u x := by
  rw [rest]; split_ifs <;> positivity

open scoped Classical in
/-- The number of neighbours of the label `m` of `M` in a choice of labels. -/
private noncomputable def hits (G : MeasuredGraph R V) (M : R) (x : R → V) (m : V) : ℕ :=
  #{s | G.adj M m s (x s)}

omit [DecidableEq R] in
private theorem hits_eq_zero {x : R → V} {m : V} :
    G.hits M x m = 0 ↔ ∀ s, ¬ G.adj M m s (x s) := by
  simp [hits, filter_eq_empty_iff]

private theorem restWeight_eq (u : R → V → ℝ) (m : V) : G.restWeight M u m
    = ∑ x, G.massProd x * (G.rest M u x * if G.hits M x m = 0 then 1 else 0) := by
  classical
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [rest]
  by_cases h1 : ∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)
  · by_cases h2 : ∀ s, ¬ G.adj M m s (x s)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left (hits_eq_zero.mpr h2), mul_one]
    · rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right (mt hits_eq_zero.mp h2), mul_zero]
  · rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h1, zero_mul]

open scoped Classical in
/-- One choice of labels with tags. -/
private theorem term_le (h : G.IsRemovable M A) (u : R → V → ℝ) (l : V → ℝ) (a : ℝ)
    {x : R → V} (hx : 0 < G.massProd x) (z : R → V) :
    (∏ r, if G.Near M A r (x r) then G.outer M A (z r) else G.mass M (z r)) *
        (if (G.split h).Indep (fun r ↦ (z r, x r)) then
          Real.exp (∑ r, G.splitLogWeight M A u l a r (z r, x r)) else 0)
      ≤ G.rest M u x * Real.exp ((∑ m, G.outer M A m * max (a - l m) 0
          + ∑ m, G.outer M A m * max (l m - a) 0) / 2
          - ∑ m, G.outer M A m * max (l m - a) 0 * G.hits M x m) *
        ∏ r, if G.Near M A r (x r) then
          G.outer M A (z r) * (Real.exp (-max (a - l (z r)) 0) *
            if G.hits M x (z r) = 0 then 1 else 0) else G.mass M (z r) := by
  set c := (∑ m, G.outer M A m * max (a - l m) 0 + ∑ m, G.outer M A m * max (l m - a) 0) / 2
    with hc
  have hrhs : 0 ≤ G.rest M u x * Real.exp (c - ∑ m, G.outer M A m * max (l m - a) 0 *
      G.hits M x m) * ∏ r, if G.Near M A r (x r) then
          G.outer M A (z r) * (Real.exp (-max (a - l (z r)) 0) *
            if G.hits M x (z r) = 0 then 1 else 0) else G.mass M (z r) := by
    refine mul_nonneg (mul_nonneg (rest_nonneg u x) (Real.exp_pos _).le) (prod_nonneg fun r _ ↦ ?_)
    have h1 := G.outer_nonneg M A (z r)
    have h2 := G.mass_nonneg M (z r)
    split_ifs <;> positivity
  split_ifs with hind
  swap
  · rwa [mul_zero]
  by_cases h0 : ∃ r, G.Near M A r (x r) ∧ G.outer M A (z r) = 0
  · obtain ⟨r, hr, h0⟩ := h0
    rw [prod_eq_zero (mem_univ r) (by rw [ite_eq_left hr, h0]), zero_mul]
    exact hrhs
  push Not at h0
  have hxr := G.mass_pos_of_massProd_pos hx
  have hfree : ∀ r, G.Near M A r (x r) → G.hits M x (z r) = 0 := by
    intro r hr
    obtain ⟨hm, hA⟩ := mass_pos_of_outer_ne (h0 r hr)
    have hrM : r ≠ M := by rintro rfl; obtain ⟨m, -, -, hm⟩ := hr; exact G.ne hm rfl
    refine hits_eq_zero.mpr fun s hs ↦ ?_
    by_cases hsr : s = r
    · subst hsr; exact h.not_adj hr (hxr s) hA hm hs
    · exact hind r s ⟨Ne.symm hsr, hrM, (G.ne hs).symm, .inr (.inl ⟨hr, hs⟩)⟩
  have hrest : G.rest M u x = Real.exp (∑ r, if r = M then 0 else u r (x r)) :=
    ite_eq_left fun r s hr hs hrs ↦ hind r s ⟨G.ne hrs, hr, hs, .inl hrs⟩
  have hw : ∀ r, G.splitLogWeight M A u l a r (z r, x r) = (if r = M then c else 0)
      + (if r = M then 0 else u r (x r))
      - (if G.Near M A r (x r) then max (a - l (z r)) 0 else 0) - G.loss M A l a r (x r) := by
    intro r
    have hloss : r = M ∨ G.Near M A r (x r) → G.loss M A l a r (x r) = 0 := by
      refine fun hr ↦ sum_eq_zero fun m _ ↦ ?_
      by_cases hm : G.outer M A m = 0
      · simp [hm]
      obtain ⟨hm, hA⟩ := mass_pos_of_outer_ne hm
      rw [ite_eq_right fun hadj ↦ ?_, mul_zero]
      rcases hr with rfl | hr
      exacts [G.ne hadj rfl, h.not_adj hr (hxr r) hA hm hadj]
    by_cases hrM : r = M
    · have hn : ¬ G.Near M A r (x r) := by
        rintro ⟨m, -, -, hm⟩; exact G.ne hm hrM.symm
      rw [hloss (.inl hrM), ite_eq_left hrM, ite_eq_left hrM, ite_eq_right hn, splitLogWeight,
        ite_eq_left hrM, ← hc]
      ring
    · by_cases hn : G.Near M A r (x r)
      · rw [hloss (.inr hn), ite_eq_right hrM, ite_eq_right hrM, ite_eq_left hn, splitLogWeight,
          ite_eq_right hrM, ite_eq_left hn]
        ring
      · rw [ite_eq_right hrM, ite_eq_right hrM, ite_eq_right hn, splitLogWeight,
          ite_eq_right hrM, ite_eq_right hn]
        ring
  have hsum : ∑ r, G.loss M A l a r (x r)
      = ∑ m, G.outer M A m * max (l m - a) 0 * G.hits M x m := by
    simp only [loss]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_sum, sum_boole, hits]
  have hprod : (∏ r, if G.Near M A r (x r) then
          G.outer M A (z r) * (Real.exp (-max (a - l (z r)) 0) *
            if G.hits M x (z r) = 0 then 1 else 0) else G.mass M (z r))
      = (∏ r, if G.Near M A r (x r) then G.outer M A (z r) else G.mass M (z r)) *
        Real.exp (-∑ r, if G.Near M A r (x r) then max (a - l (z r)) 0 else 0) := by
    rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ ↦ ?_
    split_ifs with h1 h2
    · rw [mul_one]
    · exact absurd (hfree r h1) h2
    · rw [neg_zero, Real.exp_zero, mul_one]
  rw [hprod, hrest]
  simp only [hw, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hsum]
  refine le_of_eq ?_
  rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

open scoped Classical in
/-- All choices of the tags for one choice of labels. -/
private theorem sum_term_le (h : G.IsRemovable M A) (u : R → V → ℝ) (l : V → ℝ)
    {x : R → V} (hx : 0 < G.massProd x) :
    ∑ z : R → V, (∏ r, if G.Near M A r (x r) then G.outer M A (z r) else G.mass M (z r)) *
        (if (G.split h).Indep (fun r ↦ (z r, x r)) then Real.exp
          (∑ r, G.splitLogWeight M A u l (∑ m, G.inner M A m * l m) r (z r, x r)) else 0)
      ≤ G.rest M u x * (Real.exp (-∑ m, G.mass M m * l m) *
        ∑ m, 2 * G.mass M m * (Real.exp (l m) * if G.hits M x m = 0 then 1 else 0)) := by
  set a := ∑ m, G.inner M A m * l m with ha
  set k := #{r | G.Near M A r (x r)} with hk
  refine (sum_le_sum fun z _ ↦ term_le h u l a hx z).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (rest_nonneg u x)
  -- the tags are independent
  have hz : (∑ z : R → V, ∏ r, if G.Near M A r (x r) then
          G.outer M A (z r) * (Real.exp (-max (a - l (z r)) 0) *
            if G.hits M x (z r) = 0 then 1 else 0) else G.mass M (z r))
      = (∑ m, G.outer M A m * (Real.exp (-max (a - l m) 0) *
          if G.hits M x m = 0 then 1 else 0)) ^ k := by
    have := (prod_univ_sum (fun _ : R ↦ (univ : Finset V)) fun r m ↦ if G.Near M A r (x r) then
      G.outer M A m * (Real.exp (-max (a - l m) 0) * if G.hits M x m = 0 then 1 else 0)
        else G.mass M m)
    rw [Fintype.piFinset_univ] at this
    rw [← this, hk, ← prod_const, prod_filter]
    refine prod_congr rfl fun r _ ↦ ?_
    split_ifs
    · rfl
    · exact G.sum_mass M
  -- the exponents
  have hl : 2 * ∑ m, G.mass M m * l m = a + ∑ m, G.outer M A m * l m := by
    rw [ha, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← G.inner_add_outer M A]; ring
  have hpq : ∑ m, G.outer M A m * l m = a + ∑ m, G.outer M A m * max (l m - a) 0
      - ∑ m, G.outer M A m * max (a - l m) 0 := by
    have : ∀ m, G.outer M A m * l m = a * G.outer M A m + G.outer M A m * max (l m - a) 0
        - G.outer M A m * max (a - l m) 0 := by
      intro m
      rcases le_total (l m) a with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [sum_congr rfl fun m _ ↦ this m, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      sum_outer h.half, mul_one]
  have hexp : (∑ m, G.outer M A m * max (a - l m) 0 + ∑ m, G.outer M A m * max (l m - a) 0) / 2
      - ∑ m, G.outer M A m * max (l m - a) 0 * G.hits M x m
      = -∑ m, G.mass M m * l m
        + (a + ∑ m, G.outer M A m * max (l m - a) 0 * (1 - G.hits M x m)) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    linarith
  rw [hz, hexp, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (TwinHalves.exp_mul_pow_le (G.outer_nonneg M A) (sum_outer h.half) l a
    (G.hits M x) k).trans ?_
  have hsplit : ∑ m, 2 * G.mass M m * (Real.exp (l m) * if G.hits M x m = 0 then 1 else 0)
      = ∑ m, G.inner M A m * (Real.exp (l m) * if G.hits M x m = 0 then 1 else 0)
        + ∑ m, G.outer M A m * (Real.exp (l m) * if G.hits M x m = 0 then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by rw [← G.inner_add_outer M A]; ring
  rw [hsplit]
  refine add_le_add_left ?_ _
  split_ifs with hk0
  · -- no chosen label is near `A`, so the whole half `A` is free
    refine (TwinHalves.exp_sum_le (G.inner_nonneg M A) h.half l).trans (le_of_eq ?_)
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hm : G.inner M A m = 0
    · simp [hm]
    obtain ⟨hm, hA⟩ := mass_pos_of_inner_ne hm
    have hfree : G.hits M x m = 0 := hits_eq_zero.mpr fun s hs ↦
      (filter_eq_empty_iff.mp (card_eq_zero.mp hk0)) (mem_univ s) ⟨m, hA, hm, hs⟩
    rw [ite_eq_left hfree, mul_one]
  · refine sum_nonneg fun m _ ↦ mul_nonneg (G.inner_nonneg M A m) ?_
    split_ifs <;> positivity

/-- The weighted count after the deletion is at most twice the geometric mean of `y`. -/
private theorem weight_split_le (h : G.IsRemovable M A) (u : R → V → ℝ) {y : V → ℝ}
    (hy : ∀ m, 0 < y m) (hy' : ∀ m, G.restWeight M u m ≤ y m) :
    (G.split h).weight (G.splitLogWeight M A u (fun m ↦ -Real.log (y m))
      (∑ m, G.inner M A m * -Real.log (y m)))
      ≤ 2 * Real.exp (∑ m, G.mass M m * Real.log (y m)) := by
  classical
  set l : V → ℝ := fun m ↦ -Real.log (y m) with hl
  set w := G.splitLogWeight M A u l (∑ m, G.inner M A m * l m)
  have hequiv : ∀ F : (R → V × V) → ℝ,
      ∑ b, F b = ∑ x : R → V, ∑ z : R → V, F fun r ↦ (z r, x r) := by
    intro F
    rw [sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow R (fun _ ↦ V) (fun _ ↦ V)) _ _
      fun _ ↦ rfl
  calc (G.split h).weight w
      = ∑ x : R → V, G.massProd x * ∑ z : R → V,
          (∏ r, if G.Near M A r (x r) then G.outer M A (z r) else G.mass M (z r)) *
          (if (G.split h).Indep (fun r ↦ (z r, x r)) then
            Real.exp (∑ r, w r (z r, x r)) else 0) := by
        rw [weight, hequiv]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [← mul_assoc]
        congr 1
        exact prod_mul_distrib
    _ ≤ ∑ x : R → V, G.massProd x * (G.rest M u x * (Real.exp (-∑ m, G.mass M m * l m) *
        ∑ m, 2 * G.mass M m * (Real.exp (l m) * if G.hits M x m = 0 then 1 else 0))) := by
        refine sum_le_sum fun x _ ↦ ?_
        rcases (G.massProd_nonneg x).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (sum_term_le h u l h0) h0.le
    _ = Real.exp (-∑ m, G.mass M m * l m) *
          ∑ m, 2 * G.mass M m * (Real.exp (l m) * G.restWeight M u m) := by
        simp only [restWeight_eq, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ by ring
    _ ≤ Real.exp (-∑ m, G.mass M m * l m) * ∑ m, 2 * G.mass M m * 1 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg two_pos.le (G.mass_nonneg M m))) (Real.exp_pos _).le
        rw [hl, Real.exp_neg, Real.exp_log (hy m), inv_mul_le_iff₀ (hy m), mul_one]
        exact hy' m
    _ = _ := by
        simp only [mul_one, ← mul_sum, G.sum_mass, hl, mul_neg, sum_neg_distrib, neg_neg]
        ring

/-- **Deleting a row.** If a half of the row `M` has few neighbours, the bound for the graph after
the deletion of `M` gives the bound for the original graph. -/
theorem GoodUpTo.of_split {k : ℕ} (h : G.IsRemovable M A) (hk : (G.split h).GoodUpTo k) :
    G.GoodUpTo (k + 1) := by
  intro u
  set S := ∑ m, G.mass M m * Real.exp (u M m) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun m _ ↦ mul_nonneg (G.mass_nonneg M m) (Real.exp_pos _).le
  have hε : ∀ ε : ℝ, 0 < ε → Real.exp (∑ r, ∑ v, G.mass r v * u r v)
      ≤ 2 ^ (k + 1) * G.weight u + 2 ^ (k + 1) * S * ε := by
    intro ε hε
    set y : V → ℝ := fun m ↦ G.restWeight M u m + ε with hy
    have hypos : ∀ m, 0 < y m := fun m ↦ add_pos_of_nonneg_of_pos (restWeight_nonneg u m) hε
    have h1 := ((Real.exp_le_exp.mpr (le_sum_splitLogWeight h u _ _)).trans (hk _)).trans
      (mul_le_mul_of_nonneg_left (weight_split_le h u hypos fun m ↦ le_add_of_nonneg_right hε.le)
        (by positivity))
    have hsum : ∑ m, G.mass M m * (Real.exp (u M m) * y m) = G.weight u + S * ε := by
      rw [weight_eq_sum_restWeight (M := M), hS, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun m _ ↦ by simp only [hy]; ring
    have hjensen : Real.exp (∑ m, G.mass M m * u M m + ∑ m, G.mass M m * Real.log (y m))
        ≤ G.weight u + S * ε := by
      rw [← hsum, ← sum_add_distrib]
      have := TwinHalves.exp_sum_le (G.mass_nonneg M) (G.sum_mass M) fun m ↦
        u M m + Real.log (y m)
      simpa only [mul_add, Real.exp_add, Real.exp_log (hypos _)] using this
    calc Real.exp (∑ r, ∑ v, G.mass r v * u r v)
        = Real.exp (∑ r, ∑ v, G.mass r v * u r v - ∑ m, G.mass M m * u M m) *
            Real.exp (∑ m, G.mass M m * u M m) := by rw [← Real.exp_add, sub_add_cancel]
      _ ≤ 2 ^ k * (2 * Real.exp (∑ m, G.mass M m * Real.log (y m))) *
            Real.exp (∑ m, G.mass M m * u M m) := by gcongr
      _ = 2 ^ (k + 1) * Real.exp (∑ m, G.mass M m * u M m + ∑ m, G.mass M m * Real.log (y m)) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 ^ (k + 1) * (G.weight u + S * ε) := by gcongr
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hB : 0 < 2 ^ (k + 1) * S + 1 := by positivity
  refine (hε (δ / (2 ^ (k + 1) * S + 1)) (by positivity)).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_iff₀ hB]
  nlinarith

end DenseLinks.MeasuredGraph
