module

public import ClearRows.NearRing.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transfer matrix

The matrix `(w, 1; s, w)` with `s = 1 + ε t` belongs to a place of the ring between two rows, for
the order `A`, `B` of the halves. Its powers are `(c, o; s o, c)`.

* `le_growth`: the entries for `ε` are at most `growth ε k` times those for `ε = 0`.
* `loss_same`, `loss_opposite`: the bounds for the loss.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

noncomputable section

/-- The entry of the transfer matrix for a place that can have a conflict. -/
def s (ε : ℝ) : ℝ[X] := 1 + C ε * t

/-- The entries `c` and `o` of the powers of the transfer matrix. -/
def power (ε : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | k + 1 => (w * (power ε k).1 + s ε * (power ε k).2, (power ε k).1 + w * (power ε k).2)

/-- The entry for equal halves. -/
def c (ε : ℝ) (k : ℕ) : ℝ[X] := (power ε k).1

/-- The entry for the halves `A`, `B`. -/
def o (ε : ℝ) (k : ℕ) : ℝ[X] := (power ε k).2

/-- The factor for `k` places. -/
def growth (ε : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (1 + i * ε)

variable {ε : ℝ} {k m : ℕ}

lemma c_zero : c ε 0 = 1 := rfl

lemma o_zero : o ε 0 = 0 := rfl

lemma c_succ : c ε (k + 1) = w * c ε k + s ε * o ε k := rfl

lemma o_succ : o ε (k + 1) = c ε k + w * o ε k := rfl

lemma s_zero : s 0 = 1 := by simp [s]

lemma growth_succ : growth ε (k + 1) = growth ε k * (1 + k * ε) := prod_range_succ _ _

attribute [irreducible] c o s growth

lemma growth_pos (h : 0 ≤ ε) (k : ℕ) : 0 < growth ε k := by
  rw [growth]
  exact prod_pos fun i _ ↦ by positivity

lemma growth_mul_le (h : 0 ≤ ε) (k m : ℕ) : growth ε k * growth ε m ≤ growth ε (k + m) := by
  rw [growth, growth, growth, prod_range_add]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_)
    (prod_nonneg fun i _ ↦ by positivity)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]

lemma Nonneg.s (h : 0 ≤ ε) : Nonneg (s ε) := by
  unfold NearRing.s
  nn

lemma nonneg_power (h : 0 ≤ ε) (k : ℕ) : Nonneg (c ε k) ∧ Nonneg (o ε k) := by
  have hs := Nonneg.s h
  induction k with
  | zero =>
    rw [c_zero, o_zero]
    exact ⟨Nonneg.one, Nonneg.zero⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [c_succ, o_succ]
    constructor <;> nn

lemma c_eq (k : ℕ) : c 0 k = o 0 k + X ^ k := by
  induction k with
  | zero => simp [c_zero, o_zero]
  | succ k ih =>
    rw [c_succ, o_succ, s_zero, ih, w]
    ring

lemma power_add (k m : ℕ) : c 0 (k + m) = c 0 k * c 0 m + o 0 k * o 0 m ∧
    o 0 (k + m) = o 0 k * c 0 m + c 0 k * o 0 m := by
  induction m with
  | zero => simp [c_zero, o_zero]
  | succ m ih =>
    rw [← add_assoc, c_succ, o_succ, c_succ, o_succ, s_zero, ih.1, ih.2]
    constructor <;> ring

lemma c0 (k : ℕ) : Nonneg (c 0 k) := (nonneg_power le_rfl k).1

lemma o0 (k : ℕ) : Nonneg (o 0 k) := (nonneg_power le_rfl k).2

/-- The closed form of the trace. -/
lemma two_mul_c (k : ℕ) : 2 * c 0 k = (X + C 2) ^ k + X ^ k := by
  have h : c 0 k + o 0 k = (X + C 2) ^ k := by
    induction k with
    | zero => simp [c_zero, o_zero]
    | succ k ih =>
      rw [c_succ, o_succ, s_zero, pow_succ, ← ih, w, show (C 2 : ℝ[X]) = 2 from rfl]
      ring
  linear_combination h + c_eq k

lemma t_mul_o_le (k : ℕ) : Le (t * o 0 k) (C (k : ℝ) * c 0 (k + 1)) := by
  induction k with
  | zero => simpa [o_zero] using Le.refl 0
  | succ k ih =>
    have h1 := c0 k
    have h2 := o0 k
    have h3 := o0 (k + 1)
    have e : C ((k + 1 : ℕ) : ℝ) * c 0 (k + 1 + 1) - t * o 0 (k + 1) =
        w * (C (k : ℝ) * c 0 (k + 1) - t * o 0 k) + (C (k : ℝ) * o 0 (k + 1) +
          (c 0 k + (w * o 0 k + o 0 (k + 1)))) := by
      rw [c_succ (k := k + 1), o_succ, c_succ, s_zero, t_eq, Nat.cast_succ, C_add, C_1]
      ring
    rw [Le, e]
    exact (Nonneg.w.mul ih.sub).add (by nn)

/-- **The growth of the entries.** -/
theorem le_growth (h : 0 ≤ ε) (k : ℕ) :
    Le (c ε k) (C (growth ε k) * c 0 k) ∧ Le (o ε k) (C (growth ε k) * o 0 k) := by
  induction k with
  | zero => simpa [c_zero, o_zero, growth] using ⟨Le.refl 1, Le.refl 0⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := nonneg_power h k
    have hg := (growth_pos h k).le
    have h5 := c0 k
    have h6 := o0 k
    have hs := Nonneg.s h
    constructor
    · rw [c_succ]
      refine Le.trans (q := w * (C (growth ε k) * c 0 k) + s ε * (C (growth ε k) * o 0 k))
        (by mono) ?_
      have e : C (growth ε (k + 1)) * c 0 (k + 1) -
          (w * (C (growth ε k) * c 0 k) + s ε * (C (growth ε k) * o 0 k)) =
            C (growth ε k) * (C ε * (C (k : ℝ) * c 0 (k + 1) - t * o 0 k)) := by
        rw [growth_succ, C_mul, C_add, C_mul, C_1, c_succ, s_zero, s]
        ring
      rw [Le, e]
      exact (Nonneg.C hg).mul ((Nonneg.C h).mul (t_mul_o_le k).sub)
    · rw [o_succ]
      refine Le.trans (q := C (growth ε k) * c 0 k + w * (C (growth ε k) * o 0 k))
        (by mono) ?_
      have e : C (growth ε (k + 1)) * o 0 (k + 1) -
          (C (growth ε k) * c 0 k + w * (C (growth ε k) * o 0 k)) =
            C (growth ε k) * (C ((k : ℝ) * ε) * o 0 (k + 1)) := by
        rw [growth_succ, C_mul, C_add, C_1, o_succ]
        ring
      have h7 := o0 (k + 1)
      have h8 : 0 ≤ (k : ℝ) * ε := by positivity
      rw [Le, e]
      nn

lemma X_pow_le (k : ℕ) : Le (X ^ k) (o 0 (k + 1)) := by
  have h := o0 k
  rw [Le, o_succ, c_eq, show o 0 k + X ^ k + w * o 0 k - X ^ k = o 0 k + w * o 0 k by ring]
  nn

lemma o_mul_c_le (k m : ℕ) : Le (o 0 k * c 0 m) (o 0 (k + m)) := by
  rw [Le, (power_add k m).2, add_sub_cancel_left]
  exact (c0 k).mul (o0 m)

lemma quarter : (4 : ℝ[X]) * C (1 / 4) = 1 := by
  rw [show (4 : ℝ[X]) = C 4 from rfl, ← C_mul]
  norm_num

/-- The loss for equal halves and `ε = 0`. -/
lemma loss_same_zero (h : 1 ≤ k + m) :
    Le (t * (c 0 k * c 0 m) + X * (c 0 k * o 0 m + o 0 k * c 0 m))
      (C (3 / 4) * (t * o 0 (k + m + 1))) := by
  obtain ⟨n, hn⟩ : ∃ n, k + m = n + 1 := ⟨k + m - 1, by omega⟩
  have h1 := power_add k m
  have h2 := c_eq (k + m)
  have h3 : Nonneg (o 0 (n + 1) - X ^ n) := (X_pow_le n).sub
  have h4 := o0 k
  have h5 := o0 m
  have q := quarter
  rw [Le]
  have e : C (3 / 4) * (t * o 0 (k + m + 1)) -
      (t * (c 0 k * c 0 m) + X * (c 0 k * o 0 m + o 0 k * c 0 m)) =
      t * (o 0 k * o 0 m) + X * ((C (3 / 4) * X ^ 2 + C 2 * X) * (o 0 (n + 1) - X ^ n)) +
        (C (1 / 2) * X ^ (n + 3) + C (3 / 2) * X ^ (n + 2)) := by
    rw [o_succ, show t * (c 0 k * c 0 m) = t * c 0 (k + m) - t * (o 0 k * o 0 m) by
      rw [h1.1]; ring, show c 0 k * o 0 m + o 0 k * c 0 m = o 0 (k + m) by rw [h1.2]; ring, h2, hn,
      t, w, show (C (3 / 4) : ℝ[X]) = 3 * C (1 / 4) by
        rw [show (3 : ℝ[X]) = C 3 from rfl, ← C_mul]; norm_num,
      show (C (1 / 2) : ℝ[X]) = 2 * C (1 / 4) by
        rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num,
      show (C (3 / 2) : ℝ[X]) = 6 * C (1 / 4) by
        rw [show (6 : ℝ[X]) = C 6 from rfl, ← C_mul]; norm_num, show (C 2 : ℝ[X]) = 2 from rfl]
    linear_combination (3 * X * o 0 (n + 1) + 3 * X ^ 2 * o 0 (n + 1) + X ^ (n + 3)) * q
  rw [e]
  refine ((Nonneg.t.mul (h4.mul h5)).add (Nonneg.X.mul (Nonneg.mul ?_ h3))).add ?_ <;> nn

/-- The loss for opposite halves and `ε = 0`. -/
lemma loss_opposite_zero (k m : ℕ) :
    Le (o 0 k * (t * o 0 m + C 2 * (X * c 0 m))) (C (3 / 4) * (t * o 0 (k + m + 1))) := by
  have h1 := power_add k m
  have h2 := c_eq k
  have h3 := c_eq m
  have h4 := o0 k
  have h5 := o0 m
  have h6 := c0 k
  have h7 := o0 (k + m)
  have q := quarter
  rw [Le]
  have e : C (3 / 4) * (t * o 0 (k + m + 1)) - o 0 k * (t * o 0 m + C 2 * (X * c 0 m)) =
      C (1 / 2) * (t * (o 0 k * X ^ m + X ^ k * o 0 m + X ^ k * X ^ m)) +
        C 2 * (X * (c 0 k * o 0 m)) + X * ((C (3 / 4) * X ^ 2 + C (5 / 2) * X) * o 0 (k + m)) +
          C (1 / 4) * (t * (X ^ k * X ^ m)) := by
    rw [o_succ, h1.1, h1.2, h2, h3, t, w, show (C (3 / 4) : ℝ[X]) = 3 * C (1 / 4) by
        rw [show (3 : ℝ[X]) = C 3 from rfl, ← C_mul]; norm_num,
      show (C (1 / 2) : ℝ[X]) = 2 * C (1 / 4) by
        rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num,
      show (C (5 / 2) : ℝ[X]) = 10 * C (1 / 4) by
        rw [show (10 : ℝ[X]) = C 10 from rfl, ← C_mul]; norm_num, show (C 2 : ℝ[X]) = 2 from rfl]
    linear_combination (o 0 k * (X * (X + 2) * o 0 m + 2 * X * (o 0 m + X ^ m)) +
      2 * X * (o 0 k + X ^ k) * o 0 m) * q
  rw [e]
  nn

/-- The number `d` stands for the terms with `ε`. -/
lemma growth_bound (h : 0 ≤ ε) {d : ℝ} (hk : 1 ≤ k + m)
    (hd : d ≤ 3 / 4 + (5 / 4 + (k + m : ℕ)) * ε + (k + m : ℕ) * ε ^ 2) :
    growth ε k * growth ε m * d ≤ 3 / 4 * growth ε (k + m + 2) := by
  have h1 : (1 : ℝ) ≤ (k + m : ℕ) := by exact_mod_cast hk
  have h2 := growth_mul_le h k m
  have h3 := growth_pos h (k + m)
  have h4 : 0 ≤ 3 / 4 + (5 / 4 + (k + m : ℕ)) * ε + (k + m : ℕ) * ε ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hd
    (mul_pos (growth_pos h k) (growth_pos h m)).le).trans
      ((mul_le_mul_of_nonneg_right h2 h4).trans ?_)
  rw [growth_succ, growth_succ, mul_assoc (growth ε (k + m)), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ h3.le
  push_cast at h1 ⊢
  nlinarith [mul_nonneg h (sub_nonneg.mpr h1), mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h1),
    mul_nonneg (mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h1)) (zero_le_one.trans h1)]

/-- **The loss for equal halves.** -/
theorem loss_same (h : 0 ≤ ε) (hk : 1 ≤ k + m) :
    Le (c ε (k + 1) * c ε (m + 1) - (c ε k + o ε k) * (c ε m + o ε m))
      (C (3 / 4 * growth ε (k + m + 2)) * (t * o 0 (k + m + 1))) := by
  obtain ⟨a1, a2⟩ := le_growth h k
  obtain ⟨b1, b2⟩ := le_growth h m
  obtain ⟨a3, a4⟩ := nonneg_power h k
  obtain ⟨b3, b4⟩ := nonneg_power h m
  have a5 := c0 k
  have a6 := o0 k
  have b5 := c0 m
  have b6 := o0 m
  have g1 := (growth_pos h k).le
  have g2 := (growth_pos h m).le
  let bound (x y x' y' : ℝ[X]) : ℝ[X] := t * (x * x') + X * (x * y' + y * x') +
    C ε * t * (y * (w * x' + y') + y' * (w * x + y)) + C ε * t * (C ε * t) * (y * y')
  have e1 : c ε (k + 1) * c ε (m + 1) - (c ε k + o ε k) * (c ε m + o ε m) =
      bound (c ε k) (o ε k) (c ε m) (o ε m) := by
    simp only [bound]
    rw [c_succ, c_succ, s, t, w, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  have h1 : Le (bound (c ε k) (o ε k) (c ε m) (o ε m))
      (bound (C (growth ε k) * c 0 k) (C (growth ε k) * o 0 k) (C (growth ε m) * c 0 m)
        (C (growth ε m) * o 0 m)) := by
    simp only [bound]
    mono
  have e2 : bound (C (growth ε k) * c 0 k) (C (growth ε k) * o 0 k) (C (growth ε m) * c 0 m)
      (C (growth ε m) * o 0 m) = C (growth ε k * growth ε m) *
        (t * (c 0 k * c 0 m) + X * (c 0 k * o 0 m + o 0 k * c 0 m) +
          (C ε * t * (o 0 k * c 0 (m + 1) + o 0 m * c 0 (k + 1)) +
            C ε * C ε * t * (o 0 m * (t * o 0 k)))) := by
    simp only [bound]
    rw [c_succ, c_succ, s_zero, C_mul]
    ring
  have h2 := loss_same_zero hk
  have h3 : Le (o 0 k * c 0 (m + 1)) (o 0 (k + m + 1)) := o_mul_c_le k (m + 1)
  have h4 : Le (o 0 m * c 0 (k + 1)) (o 0 (k + m + 1)) := by
    rw [show k + m + 1 = m + (k + 1) by omega]
    exact o_mul_c_le m (k + 1)
  have h5 : Le (o 0 m * (t * o 0 k)) (C (k : ℝ) * o 0 (k + m + 1)) := by
    refine Le.trans (Le.mul b6 (Nonneg.t.mul a6) (Le.refl _) (t_mul_o_le k)) ?_
    rw [mul_left_comm]
    exact Le.mul (Nonneg.C (Nat.cast_nonneg k)) (b6.mul (c0 _)) (Le.refl _) h4
  have c5 := c0 (k + 1)
  have c6 := c0 (m + 1)
  have c7 := o0 (k + m + 1)
  have h6 : Le (t * (c 0 k * c 0 m) + X * (c 0 k * o 0 m + o 0 k * c 0 m) +
      (C ε * t * (o 0 k * c 0 (m + 1) + o 0 m * c 0 (k + 1)) +
        C ε * C ε * t * (o 0 m * (t * o 0 k))))
      (C (3 / 4) * (t * o 0 (k + m + 1)) + (C ε * t * (o 0 (k + m + 1) + o 0 (k + m + 1)) +
        C ε * C ε * t * (C (k : ℝ) * o 0 (k + m + 1)))) :=
    h2.add (Le.add (Le.mul (by nn) (by nn) (Le.refl _) (h3.add h4))
      (Le.mul (by nn) (by nn) (Le.refl _) h5))
  have e3 : C (3 / 4) * (t * o 0 (k + m + 1)) + (C ε * t * (o 0 (k + m + 1) + o 0 (k + m + 1)) +
      C ε * C ε * t * (C (k : ℝ) * o 0 (k + m + 1))) =
        C (3 / 4 + 2 * ε + k * ε ^ 2) * (t * o 0 (k + m + 1)) := by
    simp only [C_add, C_mul, C_pow, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  rw [e3] at h6
  have hd : 3 / 4 + 2 * ε + k * ε ^ 2 ≤
      3 / 4 + (5 / 4 + (k + m : ℕ)) * ε + (k + m : ℕ) * ε ^ 2 := by
    have h7 : (1 : ℝ) ≤ (k + m : ℕ) := by exact_mod_cast hk
    have h8 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast at h7 ⊢
    nlinarith [mul_nonneg h (sub_nonneg.mpr h7), mul_nonneg h8 (sq_nonneg ε)]
  rw [e1]
  refine h1.trans ?_
  rw [e2]
  refine Le.trans (q := C (growth ε k * growth ε m) *
    (C (3 / 4 + 2 * ε + k * ε ^ 2) * (t * o 0 (k + m + 1))))
      (Le.mul (by nn) (by nn) (Le.refl _) h6) ?_
  rw [← mul_assoc, ← C_mul]
  have h9 := Le.C (growth_bound h hk hd)
  have : 0 ≤ growth ε k * growth ε m * (3 / 4 + 2 * ε + k * ε ^ 2) := by positivity
  exact Le.mul (Nonneg.C this) (Nonneg.t.mul c7) h9 (Le.refl _)

/-- **The loss for opposite halves.** -/
theorem loss_opposite (h : 0 ≤ ε) (k m : ℕ) :
    Le (o ε (k + 1) * (s ε * o ε (m + 2) - ((c ε m + s ε * o ε m) + (o ε m + c ε m))))
      (C (3 / 4 * growth ε (k + 1 + m + 2)) * (t * o 0 (k + 1 + m + 1))) := by
  obtain ⟨-, a2⟩ := le_growth h (k + 1)
  obtain ⟨b1, b2⟩ := le_growth h m
  obtain ⟨-, a4⟩ := nonneg_power h (k + 1)
  obtain ⟨b3, b4⟩ := nonneg_power h m
  have a6 := o0 (k + 1)
  have b5 := c0 m
  have b6 := o0 m
  have g1 := (growth_pos h (k + 1)).le
  have g2 := (growth_pos h m).le
  let bound (y x' y' : ℝ[X]) : ℝ[X] := y * (t * y' + C 2 * (X * x')) +
    C ε * t * (y * (w * x' + y') + y * (w * x' + y')) + C ε * t * (y * (t * y')) +
      C ε * t * (C ε * t) * (y * y')
  have e1 : o ε (k + 1) * (s ε * o ε (m + 2) - ((c ε m + s ε * o ε m) + (o ε m + c ε m))) =
      bound (o ε (k + 1)) (c ε m) (o ε m) := by
    simp only [bound]
    rw [o_succ (k := m + 1), c_succ, o_succ (k := m), s, t, w, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  have h1 : Le (bound (o ε (k + 1)) (c ε m) (o ε m))
      (bound (C (growth ε (k + 1)) * o 0 (k + 1)) (C (growth ε m) * c 0 m)
        (C (growth ε m) * o 0 m)) := by
    simp only [bound]
    mono
  have e2 : bound (C (growth ε (k + 1)) * o 0 (k + 1)) (C (growth ε m) * c 0 m)
      (C (growth ε m) * o 0 m) = C (growth ε (k + 1) * growth ε m) *
        (o 0 (k + 1) * (t * o 0 m + C 2 * (X * c 0 m)) +
          (C ε * t * (o 0 (k + 1) * c 0 (m + 1) + o 0 (k + 1) * c 0 (m + 1)) +
            (C ε * t * (o 0 (k + 1) * (t * o 0 m)) +
              C ε * C ε * t * (o 0 (k + 1) * (t * o 0 m))))) := by
    simp only [bound]
    rw [c_succ, s_zero, C_mul]
    ring
  have h2 := loss_opposite_zero (k + 1) m
  have h3 : Le (o 0 (k + 1) * c 0 (m + 1)) (o 0 (k + 1 + m + 1)) := o_mul_c_le (k + 1) (m + 1)
  have c6 := c0 (m + 1)
  have h5 : Le (o 0 (k + 1) * (t * o 0 m)) (C (m : ℝ) * o 0 (k + 1 + m + 1)) := by
    refine Le.trans (Le.mul a6 (Nonneg.t.mul b6) (Le.refl _) (t_mul_o_le m)) ?_
    rw [mul_left_comm]
    exact Le.mul (Nonneg.C (Nat.cast_nonneg m)) (a6.mul c6) (Le.refl _) h3
  have c7 := o0 (k + 1 + m + 1)
  have h6 := h2.add (Le.add (Le.mul (p := C ε * t) (by nn) (by nn) (Le.refl _) (h3.add h3))
    (Le.add (Le.mul (p := C ε * t) (by nn) (by nn) (Le.refl _) h5)
      (Le.mul (p := C ε * C ε * t) (by nn) (by nn) (Le.refl _) h5)))
  have e3 : C (3 / 4) * (t * o 0 (k + 1 + m + 1)) +
      (C ε * t * (o 0 (k + 1 + m + 1) + o 0 (k + 1 + m + 1)) +
        (C ε * t * (C (m : ℝ) * o 0 (k + 1 + m + 1)) +
          C ε * C ε * t * (C (m : ℝ) * o 0 (k + 1 + m + 1)))) =
        C (3 / 4 + (2 + m) * ε + m * ε ^ 2) * (t * o 0 (k + 1 + m + 1)) := by
    simp only [C_add, C_mul, C_pow, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  rw [e3] at h6
  have hd : 3 / 4 + (2 + m) * ε + m * ε ^ 2 ≤
      3 / 4 + (5 / 4 + (k + 1 + m : ℕ)) * ε + (k + 1 + m : ℕ) * ε ^ 2 := by
    have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith [mul_nonneg h8 h, mul_nonneg h8 (sq_nonneg ε), sq_nonneg ε]
  rw [e1]
  refine h1.trans ?_
  rw [e2]
  refine Le.trans (q := C (growth ε (k + 1) * growth ε m) *
    (C (3 / 4 + (2 + m) * ε + m * ε ^ 2) * (t * o 0 (k + 1 + m + 1))))
      (Le.mul (by nn) (by nn) (Le.refl _) h6) ?_
  rw [← mul_assoc, ← C_mul]
  have h9 := Le.C (growth_bound (k := k + 1) (m := m) h (by omega) hd)
  have : 0 ≤ growth ε (k + 1) * growth ε m * (3 / 4 + (2 + m) * ε + m * ε ^ 2) := by positivity
  exact Le.mul (Nonneg.C this) (Nonneg.t.mul c7) h9 (Le.refl _)

end

end ClearRows.NearRing
