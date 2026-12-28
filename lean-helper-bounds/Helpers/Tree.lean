import Helpers.Layers
import MoreTransversals.Rule

/-!
# The loads of the helpers

Every root sends charges to its helpers, to the helpers of its helpers and once more. Since every
old label blocks labels of mass at most one, every new label receives at most ten times its charge.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed bl mem_bl)
open Potential

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Averages over the target. -/
def ev (Q : (ι → κ) → ℝ) (f : (ι → κ) → ℝ) : ℝ := ∑ τ, Q τ * f τ

section

variable {Q : (ι → κ) → ℝ} (hQ : ∀ τ, 0 ≤ Q τ)

include hQ in
theorem ev_mono {f g : (ι → κ) → ℝ} (h : ∀ τ, f τ ≤ g τ) : ev Q f ≤ ev Q g :=
  sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h τ) (hQ τ)

theorem ev_add (f g : (ι → κ) → ℝ) : ev Q (fun τ ↦ f τ + g τ) = ev Q f + ev Q g := by
  simp only [ev, mul_add, sum_add_distrib]

theorem ev_mul (c : ℝ) (f : (ι → κ) → ℝ) : ev Q (fun τ ↦ c * f τ) = c * ev Q f := by
  simp only [ev, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem ev_sum {K : Type*} (S : Finset K) (f : K → (ι → κ) → ℝ) :
    ev Q (fun τ ↦ ∑ k ∈ S, f k τ) = ∑ k ∈ S, ev Q (f k) := by
  simp only [ev, mul_sum]
  exact sum_comm

include hQ in
theorem ev_nonneg {f : (ι → κ) → ℝ} (h : ∀ τ, 0 ≤ f τ) : 0 ≤ ev Q f :=
  sum_nonneg fun τ _ ↦ mul_nonneg (hQ τ) (h τ)

end

variable (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (t : ℝ)

/-- The charges in the rows of at most two blockers. -/
def up (T : ι × κ → ℝ) (u : ι × κ) : ℝ :=
  if #(bl G X u) ≤ 2 then ∑ j ∈ bl G X u, ∑ b, T (j, b) / d else 0

/-- The charges in the rows of three blockers. -/
def up3 (T : ι × κ → ℝ) (u : ι × κ) : ℝ :=
  if #(bl G X u) = 3 then ∑ j ∈ bl G X u, ∑ b, T (j, b) / d else 0

def c1 (v : ι × κ) : ℝ := if bl G X v = ∅ then 3 else 3 - t

def c2 (v : ι × κ) : ℝ := if bl G X v = ∅ then 2 else 2 + t

/-- All charges of a root. -/
def tree (f : ι × κ → ℝ) (u : ι × κ) : ℝ :=
  4 * f u + up3 G d X (fun w ↦ 4 * f w) u + up G d X (fun w ↦ c1 G X t w * f w +
    up G d X (fun y ↦ c2 G X t y * f y + up G d X f y) w) u

variable {G d X t}

omit [Fintype κ] [DecidableEq κ] in
theorem sum_parents (p : ℕ → Prop) [DecidablePred p] [Fintype κ] (T : ι × κ → ℝ) :
    ∑ u, (if p #(bl G X u) then ∑ j ∈ bl G X u, ∑ b, T (j, b) / d else 0) / d =
      ∑ v, (∑ u, (if p #(bl G X u) ∧ v.1 ∈ bl G X u then (1 : ℝ) else 0) / d) * (T v / d) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases h : p #(bl G X u)
  · simp only [h, true_and, if_true]
    rw [sum_div, ← sum_subset (subset_univ (bl G X u)) fun j _ hj ↦ by simp [hj]]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [hj, if_true, sum_div]
    exact sum_congr rfl fun b _ ↦ by ring
  · simp [h]

theorem up_nonneg {T : ι × κ → ℝ} (hT : ∀ v, 0 ≤ T v) (u : ι × κ) : 0 ≤ up G d X T u := by
  unfold up
  split_ifs
  · exact sum_nonneg fun j _ ↦ sum_nonneg fun b _ ↦ div_nonneg (hT _) (Nat.cast_nonneg _)
  · rfl

theorem up3_nonneg {T : ι × κ → ℝ} (hT : ∀ v, 0 ≤ T v) (u : ι × κ) : 0 ≤ up3 G d X T u := by
  unfold up3
  split_ifs
  · exact sum_nonneg fun j _ ↦ sum_nonneg fun b _ ↦ div_nonneg (hT _) (Nat.cast_nonneg _)
  · rfl

/-- **At most ten times the charge.** -/
theorem tree_sum {F : Finset (ι → κ)} (h : Closed G d F) {f : ι × κ → ℝ} (hf : ∀ v, 0 ≤ f v)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) : ∑ u, tree G d X t f u / d ≤ 10 * ∑ v, f v / d := by
  have hd := h.d_pos
  let P (j : ι) : ℝ := ∑ u, (if #(bl G X u) ≤ 2 ∧ j ∈ bl G X u then (1 : ℝ) else 0) / d
  let P3 (j : ι) : ℝ := ∑ u, (if #(bl G X u) = 3 ∧ j ∈ bl G X u then (1 : ℝ) else 0) / d
  have P0 (j) : 0 ≤ P j := sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have P30 (j) : 0 ≤ P3 j := sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hP (j) : P j + P3 j ≤ 1 := by
    refine le_trans ?_ (MoreTransversals.sum_blocked (X := X) h j)
    rw [← Fintype.sum_prod_type (f := fun v ↦ (if j ∈ bl G X v then (1 : ℝ) else 0) / d),
      ← sum_add_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    by_cases hj : j ∈ bl G X u
    · by_cases h2 : #(bl G X u) ≤ 2
      · have : #(bl G X u) ≠ 3 := by omega
        simp [hj, h2, this]
      · simp only [hj, h2, false_and, if_false, and_true, if_true, zero_add]
        split_ifs <;> norm_num
    · simp [hj]
  have e (T : ι × κ → ℝ) : ∑ u, up G d X T u / d = ∑ v, P v.1 * (T v / d) :=
    sum_parents (· ≤ 2) T
  have e3 (T : ι × κ → ℝ) : ∑ u, up3 G d X T u / d = ∑ v, P3 v.1 * (T v / d) :=
    sum_parents (· = 3) T
  have drop {T : ι × κ → ℝ} (hT : ∀ v, 0 ≤ T v) :
      ∑ v, P v.1 * (up G d X T v / d) ≤ ∑ v, P v.1 * (T v / d) := by
    rw [← e T]
    exact sum_le_sum fun v _ ↦ mul_le_of_le_one_left
      (div_nonneg (up_nonneg hT v) hd.le) (by linarith [hP v.1, P30 v.1])
  have c20 (v) : 0 ≤ c2 G X t v := by unfold c2; split_ifs <;> linarith
  have d1 := drop hf
  have d2 := drop (T := fun y ↦ c2 G X t y * f y + up G d X f y)
    fun v ↦ add_nonneg (mul_nonneg (c20 v) (hf v)) (up_nonneg hf v)
  simp only [tree, add_div, sum_add_distrib, e, e3, mul_add] at d2 ⊢
  have main : ∑ v, 4 * f v / d + ∑ v, P3 v.1 * (4 * f v / d) + (∑ v, P v.1 * (c1 G X t v * f v / d) +
      (∑ v, P v.1 * (c2 G X t v * f v / d) + ∑ v, P v.1 * (f v / d))) ≤ 10 * ∑ v, f v / d := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    have c : c1 G X t v + c2 G X t v = 5 := by unfold c1 c2; split_ifs <;> ring
    have f0 : 0 ≤ f v / d := div_nonneg (hf v) hd.le
    calc
      _ = (4 + 4 * P3 v.1 + P v.1 * (c1 G X t v + c2 G X t v + 1)) * (f v / d) := by ring
      _ ≤ _ := by
        rw [c]
        exact mul_le_mul_of_nonneg_right (by linarith [hP v.1, P30 v.1]) f0
  linarith

/-! ### Sums over a row -/

omit [Fintype ι] [DecidableEq ι] in
theorem sum_bon (h : (0 : ℝ) < d) (τ : ι → κ) (j : ι) : ∑ b, bon (d * t) τ (j, b) / d = t := by
  rw [← sum_div]
  simp only [bon, sum_ite_eq', mem_univ, if_true]
  field_simp

omit [DecidableEq κ] in
theorem sum_one {F : Finset (ι → κ)} (h : Closed G d F) : ∑ _b : κ, 1 / (d : ℝ) = 2 := by
  have := h.d_pos
  rw [sum_const, card_univ, h.size, nsmul_eq_mul]
  push_cast
  field_simp

theorem sum_fac {F : Finset (ι → κ)} (h : Closed G d F) (τ : ι → κ) (j : ι) :
    ∑ b, fac (d * t) τ (j, b) / d = 2 + t := by
  simp only [fac, add_div, sum_add_distrib]
  rw [sum_one h, sum_bon h.d_pos]

/-- The sum of `M * fac - 1` over part of a row. -/
theorem sum_part {F : Finset (ι → κ)} (h : Closed G d F) (ht : 0 ≤ t) (τ : ι → κ) (j : ι)
    (S : Finset κ) {M : ℝ} (hM : 1 ≤ M) :
    ∑ b ∈ S, (M * fac (d * t) τ (j, b) - 1) / d ≤ 2 * (M - 1) + t * M := by
  have hd := h.d_pos
  have h1 : ∑ b, (M * fac (d * t) τ (j, b) - 1) / d = 2 * (M - 1) + t * M := by
    simp only [sub_div, mul_div_assoc, sum_sub_distrib, ← mul_sum]
    rw [sum_fac h, sum_one h]
    ring
  rw [← h1]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ div_nonneg ?_ hd.le
  have := one_le_fac (τ := τ) (by positivity : 0 ≤ d * t) (j, b)
  nlinarith

end

end Helpers
