module

public import FreeLabel.Split
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The variance of the free mass of a row

The rows other than `i` fall into parts without conflicts between them. If the choice in one part
never blocks more than the mass `1` in row `i`, the variance of the free mass of row `i` is small.
All means are multiplied by the count, so that there are no quotients.
-/

@[expose] public section

namespace FreeLabel

open Finset
open scoped Classical

/-- The square of a difference of two sums, if both sums leave out a mass of at most `1`. -/
theorem sq_sub_le {ι : Type*} {s : Finset ι} {μ w p q : ι → ℝ} (hμ : ∀ a ∈ s, 0 ≤ μ a)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hp : ∀ a ∈ s, p a = 0 ∨ p a = 1) (hq : ∀ a ∈ s, q a = 0 ∨ q a = 1)
    (hp1 : ∑ a ∈ s, μ a * (1 - p a) ≤ 1) (hq1 : ∑ a ∈ s, μ a * (1 - q a) ≤ 1) :
    (∑ a ∈ s, μ a * w a * p a - ∑ a ∈ s, μ a * w a * q a) ^ 2 ≤
      ∑ a ∈ s, μ a * w a ^ 2 * (p a - q a) ^ 2 := by
  have key : ∀ p q : ι → ℝ, (∀ a ∈ s, p a = 0 ∨ p a = 1) → (∀ a ∈ s, q a = 0 ∨ q a = 1) →
      ∑ a ∈ s, μ a * (1 - q a) ≤ 1 → 0 ≤ ∑ a ∈ s, μ a * w a * (p a * (1 - q a)) ∧
        (∑ a ∈ s, μ a * w a * (p a * (1 - q a))) ^ 2 ≤
          ∑ a ∈ s, μ a * w a ^ 2 * (p a * (1 - q a)) := by
    intro p q hp hq hq1
    have h01 : ∀ a ∈ s, 0 ≤ p a * (1 - q a) ∧ p a * (1 - q a) ≤ 1 - q a ∧
        (p a * (1 - q a)) ^ 2 = p a * (1 - q a) := fun a ha ↦ by
      rcases hp a ha with h | h <;> rcases hq a ha with h' | h' <;> norm_num [h, h']
    have h1 : ∀ a ∈ s, 0 ≤ μ a * w a ^ 2 * (p a * (1 - q a)) := fun a ha ↦
      mul_nonneg (mul_nonneg (hμ a ha) (sq_nonneg _)) (h01 a ha).1
    refine ⟨sum_nonneg fun a ha ↦ mul_nonneg (mul_nonneg (hμ a ha) (hw a ha)) (h01 a ha).1, ?_⟩
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun a ↦ μ a * (p a * (1 - q a)))
      (fun a ha ↦ mul_nonneg (hμ a ha) (h01 a ha).1) h1 fun a ha ↦ ?_).trans
        (mul_le_of_le_one_left (sum_nonneg h1) ((sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (h01 a ha).2.1 (hμ a ha)).trans hq1))
    refine le_of_eq ?_
    linear_combination (0 : ℝ) * (h01 a ha).2.2
  obtain ⟨h1, h2⟩ := key p q hp hq hq1
  obtain ⟨h3, h4⟩ := key q p hq hp hp1
  have e1 : ∑ a ∈ s, μ a * w a * p a - ∑ a ∈ s, μ a * w a * q a =
      ∑ a ∈ s, μ a * w a * (p a * (1 - q a)) - ∑ a ∈ s, μ a * w a * (q a * (1 - p a)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have e2 : ∑ a ∈ s, μ a * w a ^ 2 * (p a - q a) ^ 2 =
      ∑ a ∈ s, μ a * w a ^ 2 * (p a * (1 - q a)) +
        ∑ a ∈ s, μ a * w a ^ 2 * (q a * (1 - p a)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha ↦ ?_
    rcases hp a ha with h | h <;> rcases hq a ha with h' | h' <;> rw [h, h'] <;> ring
  rw [e1, e2]
  linarith [mul_nonneg h1 h3]

/-- The variance as a sum over pairs. -/
theorem sum_pairs {ι : Type*} (s : Finset ι) (W f : ι → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, W x * W y * (f x - f y) ^ 2 =
      2 * ((∑ x ∈ s, W x) * ∑ x ∈ s, W x * f x ^ 2 - (∑ x ∈ s, W x * f x) ^ 2) := by
  have h : 2 * ((∑ x ∈ s, W x) * ∑ x ∈ s, W x * f x ^ 2 - (∑ x ∈ s, W x * f x) ^ 2) =
      (∑ x ∈ s, W x) * (∑ x ∈ s, W x * f x ^ 2) + (∑ x ∈ s, W x * f x ^ 2) * (∑ x ∈ s, W x) -
        2 * ((∑ x ∈ s, W x * f x) * ∑ x ∈ s, W x * f x) := by ring
  rw [h]
  rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {B B' : Finset R} {i : R}

/-- `1` if the label `v` is free, and `0` otherwise. -/
noncomputable def isFree (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (x : ∀ r, Option (L r)) : ℝ :=
  if Free G x v then 1 else 0

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem isFree_eq (v : Σ r, L r) (x : ∀ r, Option (L r)) : isFree G v x = 0 ∨ isFree G v x = 1 := by
  unfold isFree
  split_ifs <;> simp

/-- The mass of the free labels of row `i`, where the label `a` also has the weight `w a`. -/
noncomputable def freeMass (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (i : R) (w : L i → ℝ)
    (x : ∀ r, Option (L r)) : ℝ := ∑ a, m ⟨i, a⟩ * w a * isFree G ⟨i, a⟩ x

/-- The bound for the variance of `freeMass`, times the square of the count. -/
def Bounded (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) (i : R) (B : Finset R) :
    Prop := ∀ w : L i → ℝ, (∀ a, 0 ≤ w a) →
  count G m z B * total G m z B (fun x ↦ freeMass G m i w x ^ 2) ≤
    total G m z B (freeMass G m i w) ^ 2 + ∑ a, m ⟨i, a⟩ * w a ^ 2 *
      (total G m z B (isFree G ⟨i, a⟩) * (count G m z B - total G m z B (isFree G ⟨i, a⟩)))

theorem total_freeMass (w : L i → ℝ) : total G m z B (freeMass G m i w) =
    ∑ a, m ⟨i, a⟩ * w a * total G m z B (isFree G ⟨i, a⟩) := total_sum _ _ _

/-- One part that never blocks more than the mass `1`. -/
theorem bounded_of_blocked_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r)
    (h : ∀ x, Compatible G x → (∀ r ∉ B, x r = none) →
      ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) ≤ 1) : Bounded G m z i B := by
  intro w hw
  set W : (∀ r, Option (L r)) → ℝ := fun x ↦
    if Compatible G x then ∏ r, factor m z B r (x r) else 0 with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ by
    simp only [hW]
    split_ifs
    exacts [prod_factor_nonneg hm hz x, le_rfl]
  have e1 : ∀ f, total G m z B f = ∑ x, W x * f x := fun f ↦ rfl
  have e2 : count G m z B = ∑ x, W x := by simp [count, e1]
  have hx : ∀ x, W x ≠ 0 → ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) ≤ 1 := by
    intro x hx
    simp only [hW, ne_eq, ite_eq_right_iff, not_forall] at hx
    obtain ⟨hc, hx⟩ := hx
    refine h x hc fun r hr ↦ ?_
    by_contra hne
    exact hx (prod_factor_eq_zero hr hne)
  have h1 : ∑ x, ∑ y, W x * W y * (freeMass G m i w x - freeMass G m i w y) ^ 2 ≤
      ∑ a, m ⟨i, a⟩ * w a ^ 2 *
        ∑ x, ∑ y, W x * W y * (isFree G ⟨i, a⟩ x - isFree G ⟨i, a⟩ y) ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, ∑ a, m ⟨i, a⟩ * w a ^ 2 *
            (W x * W y * (isFree G ⟨i, a⟩ x - isFree G ⟨i, a⟩ y) ^ 2) := by
          refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
          by_cases hWx : W x = 0
          · simp [hWx]
          by_cases hWy : W y = 0
          · simp [hWy]
          refine (mul_le_mul_of_nonneg_left (sq_sub_le (fun a _ ↦ hm ⟨i, a⟩) (fun a _ ↦ hw a)
            (fun a _ ↦ isFree_eq _ x) (fun a _ ↦ isFree_eq _ y) (hx x hWx) (hx y hWy))
              (mul_nonneg (hW0 x) (hW0 y))).trans_eq ?_
          rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
      _ = _ := by
          simp only [mul_sum]
          rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
  have e3 : ∀ a, ∑ x, W x * isFree G ⟨i, a⟩ x ^ 2 = ∑ x, W x * isFree G ⟨i, a⟩ x := fun a ↦
    sum_congr rfl fun x _ ↦ by rcases isFree_eq (G := G) ⟨i, a⟩ x with h | h <;> rw [h] <;> ring
  simp only [sum_pairs, e3] at h1
  simp only [e1, e2]
  have e4 : ∑ a, m ⟨i, a⟩ * w a ^ 2 * (2 * ((∑ x, W x) * ∑ x, W x * isFree G ⟨i, a⟩ x -
      (∑ x, W x * isFree G ⟨i, a⟩ x) ^ 2)) = 2 * ∑ a, m ⟨i, a⟩ * w a ^ 2 *
        ((∑ x, W x * isFree G ⟨i, a⟩ x) * (∑ x, W x - ∑ x, W x * isFree G ⟨i, a⟩ x)) := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [e4] at h1
  linarith

/-- Two parts without conflicts between them. -/
theorem Bounded.union (hB : Bounded G m z i B) (hB' : Bounded G m z i B') (hm : ∀ v, 0 ≤ m v)
    (hz : ∀ r, 0 ≤ z r) (hd : Disjoint B B')
    (h : ∀ r ∈ B, ∀ s ∈ B', ∀ a b, ¬ G.Adj ⟨s, b⟩ ⟨r, a⟩) : Bounded G m z i (B ∪ B') := by
  intro w hw
  set C := count G m z B with hC
  set C' := count G m z B' with hC'
  set q : L i → ℝ := fun a ↦ total G m z B (isFree G ⟨i, a⟩) with hq
  set q' : L i → ℝ := fun a ↦ total G m z B' (isFree G ⟨i, a⟩) with hq'
  have h0 : ∀ a x, 0 ≤ isFree G ⟨i, a⟩ x := fun a x ↦ by
    rcases isFree_eq (G := G) ⟨i, a⟩ x with h | h <;> norm_num [h]
  have hC0 : 0 ≤ C := total_nonneg hm hz fun _ ↦ zero_le_one
  have hq0 : ∀ a, 0 ≤ q' a := fun a ↦ total_nonneg hm hz (h0 a)
  have hfree : ∀ x, (∀ r ∉ B ∪ B', x r = none) → ∀ a,
      isFree G ⟨i, a⟩ x = isFree G ⟨i, a⟩ (keep B x) * isFree G ⟨i, a⟩ (keep B' x) := by
    intro x hx a
    have := free_iff_keep (G := G) hx ⟨i, a⟩
    unfold isFree
    by_cases h1 : Free G (keep B x) ⟨i, a⟩
    · by_cases h2 : Free G (keep B' x) ⟨i, a⟩
      · rw [ite_eq_left (this.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, one_mul]
      · rw [ite_eq_right fun h' ↦ h2 (this.mp h').2, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right fun h' ↦ h1 (this.mp h').1, ite_eq_right h1, zero_mul]
  have e1 : count G m z (B ∪ B') = C * C' := by
    have := total_union (m := m) (z := z) hd h fun _ _ ↦ 1
    rw [count, this, mul_comm, hC, count, ← total_const_mul]
    simp [hC', count]
  have e2 : ∀ a, total G m z (B ∪ B') (isFree G ⟨i, a⟩) = q a * q' a := by
    intro a
    rw [total_congr (hfree · · a), total_union hd h fun x y ↦
      isFree G ⟨i, a⟩ x * isFree G ⟨i, a⟩ y]
    have h1 : ∀ x, total G m z B' (fun y ↦ isFree G ⟨i, a⟩ x * isFree G ⟨i, a⟩ y) =
        q' a * isFree G ⟨i, a⟩ x := fun x ↦ by rw [total_const_mul, mul_comm]
    simp only [h1]
    rw [total_const_mul, mul_comm]
  have e3 : ∀ x y, ∑ a, m ⟨i, a⟩ * w a * (isFree G ⟨i, a⟩ x * isFree G ⟨i, a⟩ y) =
      freeMass G m i (fun a ↦ w a * isFree G ⟨i, a⟩ x) y := fun x y ↦
    sum_congr rfl fun a _ ↦ by ring
  have e4 : total G m z (B ∪ B') (fun x ↦ freeMass G m i w x ^ 2) = total G m z B fun x ↦
      total G m z B' fun y ↦ freeMass G m i (fun a ↦ w a * isFree G ⟨i, a⟩ x) y ^ 2 := by
    rw [← total_union hd h fun x y ↦ freeMass G m i (fun a ↦ w a * isFree G ⟨i, a⟩ x) y ^ 2]
    refine total_congr fun x hx ↦ ?_
    rw [← e3, freeMass]
    simp only [hfree x hx]
  have h1 : C' * total G m z (B ∪ B') (fun x ↦ freeMass G m i w x ^ 2) ≤
      total G m z B (fun x ↦ freeMass G m i (fun a ↦ w a * q' a) x ^ 2) +
        ∑ a, m ⟨i, a⟩ * w a ^ 2 * (q' a * (C' - q' a)) * q a := by
    rw [e4, ← total_const_mul, ← total_sum, ← total_add]
    refine total_mono hm hz fun x ↦ ?_
    refine (hB' _ fun a ↦ mul_nonneg (hw a) (h0 a x)).trans (add_le_add (le_of_eq ?_)
      (le_of_eq (sum_congr rfl fun a _ ↦ ?_)))
    · rw [total_freeMass, freeMass]
      congr 1
      exact sum_congr rfl fun a _ ↦ by ring
    · rcases isFree_eq (G := G) ⟨i, a⟩ x with h | h <;> rw [h] <;> ring
  have h2 := hB (fun a ↦ w a * q' a) fun a ↦ mul_nonneg (hw a) (hq0 a)
  have h3 := mul_le_mul_of_nonneg_left h1 hC0
  rw [e1, total_freeMass]
  rw [total_freeMass] at h2
  simp only [e2]
  have e5 : ∑ a, m ⟨i, a⟩ * w a ^ 2 * (q a * q' a * (C * C' - q a * q' a)) =
      ∑ a, m ⟨i, a⟩ * (w a * q' a) ^ 2 * (q a * (C - q a)) +
        C * ∑ a, m ⟨i, a⟩ * w a ^ 2 * (q' a * (C' - q' a)) * q a := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have e6 : ∑ a, m ⟨i, a⟩ * w a * (q a * q' a) = ∑ a, m ⟨i, a⟩ * (w a * q' a) * q a :=
    sum_congr rfl fun a _ ↦ by ring
  rw [e5, e6]
  linarith

/-- The second moment of the free mass of a row of mass `2`. -/
theorem Bounded.sq_le (hB : Bounded G m z i B) (hm : ∀ v, 0 ≤ m v) (h2 : ∑ a, m ⟨i, a⟩ = 2) :
    count G m z B * total G m z B (fun x ↦ freeMass G m i 1 x ^ 2) ≤
      count G m z B * total G m z B (freeMass G m i 1) +
        total G m z B (freeMass G m i 1) ^ 2 / 2 := by
  have h1 := hB 1 fun _ ↦ zero_le_one
  have h3 : total G m z B (freeMass G m i 1) ^ 2 ≤
      2 * ∑ a, m ⟨i, a⟩ * total G m z B (isFree G ⟨i, a⟩) ^ 2 := by
    rw [total_freeMass, ← h2]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ ↦ hm _)
      (fun a _ ↦ mul_nonneg (hm _) (sq_nonneg _)) fun a _ ↦ le_of_eq ?_
    simp only [Pi.one_apply]
    ring
  have e1 : ∑ a, m ⟨i, a⟩ * (1 : L i → ℝ) a ^ 2 * (total G m z B (isFree G ⟨i, a⟩) *
      (count G m z B - total G m z B (isFree G ⟨i, a⟩))) =
        count G m z B * total G m z B (freeMass G m i 1) -
          ∑ a, m ⟨i, a⟩ * total G m z B (isFree G ⟨i, a⟩) ^ 2 := by
    rw [total_freeMass, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.one_apply]
    ring
  rw [e1] at h1
  linarith

end FreeLabel
