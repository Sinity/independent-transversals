module

public import ClearRows.NearRing.Choice
import Mathlib.Tactic.Ring

/-!
# The gain from missing ring conflicts

`gain`: if only ring conflicts count, the mean exceeds the value of the ring by at least
the probability of the missing ring conflicts times `C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))`.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {n : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- The indicator of a missing ring conflict. -/
def lack (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool) (j : ZMod n) (u v : V) :
    ℝ :=
  if a j u = false ∧ a (j + 1) v = true ∧ ¬ G.Adj u v then 1 else 0

/-- The sum of the probabilities of the missing ring conflicts. -/
def missing [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)
    (P : ZMod n → V → ℝ) : ℝ :=
  ∑ j, ∑ u, ∑ v, P j u * P (j + 1) v * lack G a j u v

/-- A sum over the labels of a row for a function of their halves. -/
lemma sum_halves (h : Rows P a) (i : ZMod n) (g : Bool → ℝ[X]) :
    ∑ u, C (P i u) * g (a i u) = ∑ x, C (1 / 2) * g x := by
  have e (u : V) : C (P i u) * g (a i u) = C (if a i u then P i u else 0) * g true +
      C (if a i u then 0 else P i u) * g false := by
    cases a i u <;> simp
  rw [sum_congr rfl fun u _ ↦ e u, sum_add_distrib, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum,
    h.sum_true, h.sum_false, Fintype.sum_bool]

/-- An arc of the ring itself. -/
lemma arc_ring (h : Rows P a) (i : ZMod n) (m : ℕ) (u v : V) :
    arc (fun i u ↦ C (P i u)) (fun j u v ↦ T 0 (a j u) (a (j + 1) v)) i m u v =
      C (1 / 2) ^ m * pw 0 (m + 1) (a i u) (a (i + (m + 1 : ℕ)) v) := by
  induction m generalizing v with
  | zero =>
    rw [arc, pow_zero, one_mul, zero_add, Nat.cast_one]
    cases a i u <;> cases a (i + 1) v <;> simp [pw, T, c_succ, o_succ, c_zero, o_zero]
  | succ m ih =>
    simp only [arc, ih]
    have e := sum_halves h (i + (m + 1 : ℕ)) fun l ↦ C (1 / 2) ^ m * pw 0 (m + 1) (a i u) l *
      T 0 l (a (i + (m + 1 : ℕ) + 1) v)
    rw [← pw_mul (m + 1), Nat.cast_add_one (m + 1), ← add_assoc]
    simp only [mul_left_comm _ (C (P _ _)), ← mul_assoc] at e ⊢
    rw [e, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring

lemma le_prod {I : Type*} [DecidableEq I] {f g d : I → ℝ[X]} (hg : ∀ i, Nonneg (g i))
    (hd : ∀ i, Nonneg (d i)) (h : ∀ i, f i = g i + d i) (h1 : ∀ i, d i * g i = d i)
    (s : Finset I) : Le ((∏ i ∈ s, g i) * (1 + ∑ i ∈ s, d i)) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Le.refl 1
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, h]
    have p1 : Nonneg (∏ i ∈ s, g i) := Nonneg.prod fun i _ ↦ hg i
    have p2 : Nonneg (∑ i ∈ s, d i) := Nonneg.sum fun i _ ↦ hd i
    have p3 := hg i
    have p4 := hd i
    refine Le.trans (q := (g i + d i) * ((∏ i ∈ s, g i) * (1 + ∑ i ∈ s, d i))) ?_
      (Le.mul (by nn) (by nn) (Le.refl _) ih)
    rw [Le, show (g i + d i) * ((∏ i ∈ s, g i) * (1 + ∑ i ∈ s, d i)) -
      g i * (∏ i ∈ s, g i) * (1 + (d i + ∑ i ∈ s, d i)) =
        d i * ((∏ i ∈ s, g i) * ∑ i ∈ s, d i) + (d i - d i * g i) * ∏ i ∈ s, g i by ring, h1,
      sub_self, zero_mul, add_zero]
    nn

variable [NeZero n]

/-- The value of the ring. -/
lemma mean_eq (h : Rows P a) (hn : 2 ≤ n) :
    mean (fun i u ↦ C (P i u)) (fun x ↦ ∏ j, T 0 (a j (x j)) (a (j + 1) (x (j + 1)))) =
      C (1 / 2) ^ n * (2 * c 0 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 (i : ZMod (m + 2)) : ∑ u, C (P i u) = 1 := by rw [← map_sum, h.sum_one, C_1]
  have e := mean_ring (F := fun j u v ↦ T 0 (a j u) (a (j + 1) v)) h1 0 (a := 0) (b := m)
    (by omega) fun _ _ ↦ 1
  simp only [one_mul] at e
  have e0 : (0 : ZMod (m + 2)) + ((0 + 1 : ℕ) : ZMod (m + 2)) + ((m + 1 : ℕ) : ZMod (m + 2)) =
      0 := by
    rw [zero_add, ← Nat.cast_add, show 0 + 1 + (m + 1) = m + 2 by omega, ZMod.natCast_self]
  rw [e]
  simp only [arc_ring h, e0]
  have e1 (u : V) := sum_halves h ((0 : ZMod (m + 2)) + ((0 + 1 : ℕ) : ZMod (m + 2))) fun y ↦
    C (1 / 2) ^ 0 * pw 0 (0 + 1) (a 0 u) y * (C (1 / 2) ^ m * pw 0 (m + 1) y (a 0 u))
  simp only [mul_assoc (C (P 0 _)), ← mul_sum] at e1 ⊢
  simp only [e1]
  rw [sum_halves h 0 fun x ↦ C (1 / 2) *
    ∑ y, C (1 / 2) ^ 0 * pw 0 (0 + 1) x y * (C (1 / 2) ^ m * pw 0 (m + 1) y x)]
  simp only [Fintype.sum_bool, pw, c_succ, o_succ, c_zero, o_zero, s_zero]
  ring

/-- **The gain.** -/
theorem gain (h : Rows P a) (hn : 2 ≤ n) :
    Le (C (missing G a P) * (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))))
      (mean (fun i u ↦ C (P i u)) (fun x ↦ ∏ j, factor G a j (x j) (x (j + 1))) -
        C (1 / 2) ^ n * (2 * c 0 n)) := by
  have h1 (i : ZMod n) : ∑ u, C (P i u) = 1 := by rw [← map_sum, h.sum_one, C_1]
  have l0 (j : ZMod n) (u v : V) : 0 ≤ lack G a j u v := by
    rw [lack]
    split_ifs <;> norm_num
  let g (x : ZMod n → V) (j : ZMod n) : ℝ[X] := T 0 (a j (x j)) (a (j + 1) (x (j + 1)))
  have e (x : ZMod n → V) : Le (∑ j, C (lack G a j (x j) (x (j + 1))) * t * ∏ j, g x j)
      (∏ j, factor G a j (x j) (x (j + 1)) - ∏ j, g x j) := by
    have := le_prod (f := fun j ↦ factor G a j (x j) (x (j + 1))) (g := g x)
      (d := fun j ↦ C (lack G a j (x j) (x (j + 1))) * t)
      (fun j ↦ (one_le_T le_rfl _ _).nonneg Nonneg.one)
      (fun j ↦ (Nonneg.C (l0 _ _ _)).mul Nonneg.t) (fun j ↦ ?_) (fun j ↦ ?_) univ
    · rw [Le, ← sum_mul, show ∏ j, factor G a j (x j) (x (j + 1)) - ∏ j, g x j -
        (∑ j, C (lack G a j (x j) (x (j + 1))) * t) * ∏ j, g x j =
          ∏ j, factor G a j (x j) (x (j + 1)) -
            (∏ j, g x j) * (1 + ∑ j, C (lack G a j (x j) (x (j + 1))) * t) by ring]
      exact this.sub
    all_goals
      dsimp only [g]
      rw [lack]
      try rw [factor]
      split_ifs with hc
      · simp [hc.1, hc.2.1, T, s_zero]
      · simp
  have key (j : ZMod n) : mean (fun i u ↦ C (P i u))
      (fun x ↦ C (lack G a j (x j) (x (j + 1))) * t * ∏ j, g x j) =
        C (∑ u, ∑ v, P j u * P (j + 1) v * lack G a j u v) *
          (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := mean_ring (F := fun j u v ↦ T 0 (a j u) (a (j + 1) v)) h1 j (a := 0) (b := m)
      (by omega) fun u v ↦ C (lack G a j u v) * t
    have e0 : j + 1 + ((m + 1 : ℕ) : ZMod (m + 2)) = j := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, show 1 + (m + 1) = m + 2 by omega,
        ZMod.natCast_self, add_zero]
    simp only [arc_ring h, zero_add, Nat.cast_one, e0] at e
    rw [e]
    simp only [map_sum, sum_mul]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [lack]
    split_ifs with hc
    · simp only [hc.1, hc.2.1, pw, o_succ, c_zero, o_zero, s_zero, C_mul, C_1, Nat.add_sub_cancel,
        show m + 2 - 1 = m + 1 from rfl]
      ring
    · simp
  rw [← mean_eq h hn, missing, map_sum, sum_mul, ← sum_congr rfl fun j _ ↦ key j, ← mean_sum,
    ← mean_sub]
  exact mean_le h e

end ClearRows.NearRing
