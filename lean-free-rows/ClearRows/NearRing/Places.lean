module

public import ClearRows.NearRing.Compare
public import ClearRows.NearRing.Halves
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Ring

/-!
# The factors of the places

A place of the ring lies between two rows `i` and `i + 1`. The label of a row of the half `false`
can have a ring conflict with the next row, and one of the half `true` with the row before. So each
row belongs to one place, and `factor` is the factor of a place: `w` for each row that belongs to it
and has no ring conflict. In the loss some places have the factor `f - 1` or `1` in place of `f`.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

/-- The transfer matrix. -/
noncomputable def T (ε : ℝ) : Bool → Bool → ℝ[X]
  | true, true => w
  | true, false => 1
  | false, true => s ε
  | false, false => w

/-- The powers of the transfer matrix. -/
noncomputable def pw (ε : ℝ) (m : ℕ) : Bool → Bool → ℝ[X]
  | true, true => c ε m
  | true, false => o ε m
  | false, true => s ε * o ε m
  | false, false => c ε m

/-- The factors `f`, `f - 1` and `1`. -/
noncomputable def change : Option Bool → ℝ[X] → ℝ[X]
  | none, f => f
  | some true, f => f - 1
  | some false, _ => 1

variable {n : ℕ} {ε : ℝ}

section Arcs

variable {M : ZMod n → Bool → Bool → ℝ[X]} {i : ZMod n} {m : ℕ}

lemma pw_mul (m : ℕ) (x y : Bool) : ∑ l, pw ε m x l * T ε l y = pw ε (m + 1) x y := by
  cases x <;> cases y <;> simp only [Fintype.sum_bool, pw, T, c_succ, o_succ] <;> ring

lemma mul_pw (m : ℕ) (x y : Bool) : ∑ l, T ε x l * pw ε m l y = pw ε (m + 1) x y := by
  cases x <;> cases y <;> simp only [Fintype.sum_bool, pw, T, c_succ, o_succ] <;> ring

/-- An arc in which only the first place is changed. -/
lemma arc_first (h : ∀ k : ℕ, 1 ≤ k → k ≤ m → M (i + k) = T ε) (x y : Bool) :
    arc (fun _ _ ↦ C (1 / 2)) M i m x y = C (1 / 2) ^ m * ∑ l, M i x l * pw ε m l y := by
  induction m generalizing y with
  | zero => cases y <;> simp [arc, pw, c_zero, o_zero]
  | succ m ih =>
    simp only [arc, ih fun k hk hk' ↦ h k hk (by omega), h (m + 1) (by omega) le_rfl,
      ← pw_mul m, Fintype.sum_bool]
    ring

/-- An arc without changes. -/
lemma arc_eq (h : ∀ k : ℕ, k ≤ m → M (i + k) = T ε) (x y : Bool) :
    arc (fun _ _ ↦ C (1 / 2)) M i m x y = C (1 / 2) ^ m * pw ε (m + 1) x y := by
  rw [arc_first (ε := ε) fun k _ hk ↦ h k hk, ← mul_pw]
  have := h 0 (Nat.zero_le m)
  rw [Nat.cast_zero, add_zero] at this
  rw [this]

/-- An arc in which only the last place is changed. -/
lemma arc_last (h : ∀ k : ℕ, k < m → M (i + k) = T ε) (x y : Bool) :
    arc (fun _ _ ↦ C (1 / 2)) M i m x y = C (1 / 2) ^ m * ∑ l, pw ε m x l * M (i + m) l y := by
  cases m with
  | zero => cases x <;> simp [arc, pw, c_zero, o_zero]
  | succ m =>
    have e := arc_eq (m := m) fun k hk ↦ h k (Nat.lt_succ_of_le hk)
    simp only [arc, e, Fintype.sum_bool]
    ring

/-- An arc in which only the first and the last place are changed. -/
lemma arc_both (h : ∀ k : ℕ, 1 ≤ k → k ≤ m → M (i + k) = T ε) (x y : Bool) :
    arc (fun _ _ ↦ C (1 / 2)) M i (m + 1) x y = C (1 / 2) ^ (m + 1) *
      ∑ l, (∑ k, M i x k * pw ε m k l) * M (i + (m + 1 : ℕ)) l y := by
  simp only [arc, arc_first h, Fintype.sum_bool]
  ring

end Arcs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)

/-- The factor of the place between the rows `j` and `j + 1`. -/
noncomputable def factor (j : ZMod n) (u v : V) : ℝ[X] :=
  if a j u = false ∧ a (j + 1) v = true ∧ ¬ G.Adj u v then 1 + t else T 0 (a j u) (a (j + 1) v)

/-- For each label, the ring conflicts that are missing have the weight `ε / 2` at most. -/
structure Near (P : ZMod n → V → ℝ) (ε : ℝ) : Prop where
  right : ∀ i u, P i u ≠ 0 → a i u = false →
    ∑ v, (if a (i + 1) v = true ∧ ¬ G.Adj u v then P (i + 1) v else 0) ≤ ε / 2
  left : ∀ i v, P (i + 1) v ≠ 0 → a (i + 1) v = true →
    ∑ u, (if a i u = false ∧ ¬ G.Adj u v then P i u else 0) ≤ ε / 2

variable {G a} {P : ZMod n → V → ℝ}

lemma s_sub (ε : ℝ) : s ε = 1 + C ε * t := by rw [s]

lemma one_le_T (h : 0 ≤ ε) (x y : Bool) : Le 1 (T ε x y) := by
  have h1 : Le 1 w := by
    rw [Le, w, add_sub_cancel_left]
    exact Nonneg.X
  have h2 : Le 1 (s ε) := by
    rw [Le, s_sub, add_sub_cancel_left]
    nn
  cases x <;> cases y
  exacts [h1, h2, Le.refl 1, h1]

omit [Fintype V] in
lemma one_le_factor (j : ZMod n) (u v : V) : Le 1 (factor G a j u v) := by
  rw [factor]
  split_ifs
  · rw [Le, add_sub_cancel_left]
    exact Nonneg.t
  · exact one_le_T le_rfl _ _

lemma Le.change {p q : ℝ[X]} (h : Le p q) : ∀ k, Le (change k p) (change k q)
  | none => h
  | some true => by
    rw [NearRing.change, NearRing.change, Le, sub_sub_sub_cancel_right]
    exact h.sub
  | some false => Le.refl _

lemma nonneg_change {p : ℝ[X]} (h : Le 1 p) : ∀ k, Nonneg (change k p)
  | none => h.nonneg Nonneg.one
  | some true => h.sub
  | some false => Nonneg.one

/-- The factors that can have a conflict, for each kind of change. -/
lemma change_eq (k : Option Bool) : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    ∀ p : ℝ[X], change k (1 + p) = C α + C β * p := by
  rcases k with _ | _ | _
  · exact ⟨1, 1, by simp, by simp, fun p ↦ by simp [change]⟩
  · exact ⟨1, 0, by simp, by simp, fun p ↦ by simp [change]⟩
  · exact ⟨0, 1, by simp, by simp, fun p ↦ by simp [change]⟩

/-- **The places are bounded by the transfer matrix**, also after a change. -/
theorem dom (h : Rows P a) (hN : Near G a P ε) (hε : 0 ≤ ε) (k : Option Bool) (i : ZMod n) :
    Dom (P i) (P (i + 1)) (a i) (a (i + 1)) (fun u v ↦ change k (factor G a i u v))
      (fun x y ↦ change k (T ε x y)) := by
  obtain ⟨α, β, hα, hβ, e⟩ := change_eq k
  -- One row of the average, for a set of weights with sum one half.
  have avg (p : V → ℝ) (A N : V → Prop) [DecidablePred A] [DecidablePred N]
      (h1 : ∑ v, (if A v then p v else 0) = 1 / 2)
      (h2 : ∑ v, (if A v ∧ N v then p v else 0) ≤ ε / 2) :
      Le (∑ v, if A v then C (p v) * change k (if N v then 1 + t else 1) else 0)
        (C (1 / 2) * change k (T ε false true)) := by
    have e1 (v : V) : (if A v then C (p v) * change k (if N v then 1 + t else 1) else 0) =
        C (if A v then p v else 0) * C α + C (if A v ∧ N v then p v else 0) * (C β * t) := by
      have e0 := e 0
      rw [add_zero, mul_zero, add_zero] at e0
      by_cases hA : A v <;> by_cases hN : N v <;> simp [hA, hN, e, e0, mul_add]
    rw [sum_congr rfl fun v _ ↦ e1 v, sum_add_distrib, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum,
      h1, T, s_sub, e, mul_add]
    refine Le.add (Le.refl _) ?_
    rw [show C (1 / 2) * (C β * (C ε * t)) = C (ε / 2) * (C β * t) by
      rw [show ε / 2 = 1 / 2 * ε by ring, C_mul]; ring, Le, ← sub_mul]
    exact (Le.C h2).sub.mul ((Nonneg.C hβ).mul Nonneg.t)
  refine ⟨fun u v ↦ nonneg_change (one_le_factor i u v) k,
    fun x y ↦ nonneg_change (one_le_T hε x y) k, fun u v _ _ huv ↦ Le.change ?_ k,
    fun u hu hau ↦ ?_, fun v hv hav ↦ ?_⟩
  · have h1 : ¬ (a i u = false ∧ a (i + 1) v = true ∧ ¬ G.Adj u v) := by
      rintro ⟨h1, h2, -⟩
      simp [h1, h2] at huv
    rw [factor, ite_eq_right h1]
    revert huv
    cases a i u <;> cases a (i + 1) v <;> simp [T, Le.refl]
  · have := avg (P (i + 1)) (fun v ↦ a (i + 1) v = true) (fun v ↦ ¬ G.Adj u v)
      (h.sum_true (i + 1)) (hN.right i u hu hau)
    refine Eq.subst (motive := fun p ↦ Le p _) (sum_congr rfl fun v _ ↦ ?_) this
    by_cases hv : a (i + 1) v = true <;> simp [factor, hau, hv, T, s_zero]
  · have h1 : ∑ u, (if a i u = false then P i u else 0) = 1 / 2 := by
      rw [← h.sum_false i]
      exact sum_congr rfl fun u _ ↦ by cases a i u <;> simp
    have := avg (P i) (fun u ↦ a i u = false) (fun u ↦ ¬ G.Adj u v) h1 (hN.left i v hv hav)
    refine Eq.subst (motive := fun p ↦ Le p _) (sum_congr rfl fun u _ ↦ ?_) this
    cases hu : a i u <;> simp [factor, hav, hu, T, s_zero]

end ClearRows.NearRing
