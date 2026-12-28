import Ring.Main

/-!
# The ring as a system, and the ring as the minimum

`split n d` has `d` labels of weight `1 / d` in each half. This is the graph with `n` parts of `2d`
vertices in which every vertex has exactly `d` neighbours in other parts.
-/

open Finset

namespace Ring

open ExactRows

section
variable {V : Type} [Fintype V] {n : ℕ} [NeZero n] {G : System V n} {up : V → Bool}

/-- In a ring every label meets conflict mass exactly one. -/
theorem load_eq (h : IsRing G up) (x : V) : G.load x = 1 := by
  classical
  rw [System.load]
  cases hx : up x
  · rw [← h.mass (G.row x - 1) true]
    refine sum_congr rfl fun y _ ↦ if_congr ?_ rfl rfl
    rw [h.edge, eq_sub_iff_add_eq]
    simp only [hx, true_and, Bool.false_eq_true, false_and, false_or]
    exact ⟨fun h ↦ ⟨h.2.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.symm⟩⟩
  · rw [← h.mass (G.row x + 1) false]
    refine sum_congr rfl fun y _ ↦ if_congr ?_ rfl rfl
    rw [h.edge]
    simp [hx, and_comm]

omit [NeZero n] in
/-- The total weight is the sum over all sizes. -/
theorem Q_eq_sum [DecidableEq V] (G : System V n) (t : ℝ) :
    Q G t = ∑ k ∈ range (n + 1), t ^ k * G.T k := by
  classical
  rw [Q, ← sum_fiberwise_of_maps_to (t := range (n + 1)) (g := card) fun s hs ↦ ?_]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [System.T, mul_sum]
    refine sum_congr ?_ fun s hs ↦ ?_
    · ext s
      rw [mem_filter, mem_filter, and_iff_right (mem_univ s), G.memS, and_comm]
    · rw [prod_mul_distrib, prod_const, (G.memS.mp hs).1]
  · rw [mem_filter] at hs
    rw [mem_range, Nat.lt_succ_iff, ← Fintype.card_fin n, ← card_univ]
    refine card_le_card_of_injOn G.row (fun _ _ ↦ mem_coe.mpr (mem_univ _)) fun x hx y hy e ↦ ?_
    by_contra hxy
    exact (hs.2 hx hy hxy).1 e

/-- The ring with the usual expression for its total weight. -/
theorem Q_sqrt (h : IsRing G up) {t : ℝ} (ht : 0 ≤ t) :
    Q G t = ((1 + √(1 + 4 * t)) / 2) ^ (2 * n) + ((√(1 + 4 * t) - 1) / 2) ^ (2 * n) := by
  have e := Real.sq_sqrt (show 0 ≤ 1 + 4 * t by linarith)
  rw [Q_eq h (r := (1 + √(1 + 4 * t)) / 2) (by linear_combination e / 4)]
  ring

/-- The probability that a given row of the ring stays empty. -/
theorem vacant_div (h : IsRing G up) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    vacant G i t / Q G t =
      (((1 + √(1 + 4 * t)) / 2) ^ (2 * n) - ((√(1 + 4 * t) - 1) / 2) ^ (2 * n)) /
      (√(1 + 4 * t) *
        (((1 + √(1 + 4 * t)) / 2) ^ (2 * n) + ((√(1 + 4 * t) - 1) / 2) ^ (2 * n))) := by
  have e := Real.sq_sqrt (show 0 ≤ 1 + 4 * t by linarith)
  have hs : 0 < √(1 + 4 * t) := Real.sqrt_pos.mpr (by linarith)
  have h1 := vacant_eq h i (t := t) (r := (1 + √(1 + 4 * t)) / 2) (by linear_combination e / 4)
  rw [Q_sqrt h ht]
  rw [show (1 + √(1 + 4 * t)) / 2 - 1 = (√(1 + 4 * t) - 1) / 2 by ring,
    show 2 * ((1 + √(1 + 4 * t)) / 2) - 1 = √(1 + 4 * t) by ring] at h1
  rw [← h1, mul_div_mul_left _ _ hs.ne']

/-- Choices in all rows. -/
theorem T_full [DecidableEq V] (h : IsRing G up) : G.T n = 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [T_eq h le_rfl, System.ringValue, show 2 * n - n = n by omega, Nat.choose_self]
  field_simp
  ring

/-- **Three rows.** The ring has the least weight on three rows among all systems of `n` rows. -/
theorem three_least [DecidableEq V] (h : IsRing G up) (hn : 3 ≤ n) {W : Type} [Fintype W]
    [DecidableEq W] (H : System W n) (hH : ∀ x, H.load x ≤ 1) : G.T 3 ≤ H.T 3 := by
  rw [T_eq h hn]
  exact H.three hn hH

end

variable (n d : ℕ) [NeZero n] [NeZero d]

lemma add_one_ne (hn : 2 ≤ n) (a : Fin n) : a + 1 ≠ a := by
  rw [Ne, Fin.ext_iff, val_succ hn]
  split_ifs <;> omega

/-- The ring with `d` labels of weight `1 / d` in each half. -/
noncomputable def split (hn : 2 ≤ n) : System (Fin n × Bool × Fin d) n where
  row x := x.1
  w _ := 1 / d
  pos _ := by positivity
  mass i := by
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp only [Fintype.sum_prod_type]
    rw [sum_eq_single i (by simp +contextual) (by simp)]
    simp
  edge x y := (x.2.1 = true ∧ y.2.1 = false ∧ y.1 = x.1 + 1) ∨
    (y.2.1 = true ∧ x.2.1 = false ∧ x.1 = y.1 + 1)
  sym h := h.symm
  cross {x y} h e := by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact add_one_ne n hn x.1 (h.symm.trans e.symm)
    · exact add_one_ne n hn y.1 (h.symm.trans e)

theorem split_isRing (hn : 2 ≤ n) : IsRing (split n d hn) (fun x ↦ x.2.1) where
  mass i b := by
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp only [split, Fintype.sum_prod_type]
    rw [sum_eq_single i (by simp +contextual) (by simp), sum_eq_single b (by simp +contextual)
      (by simp)]
    simp [this]
  edge _ _ := Iff.rfl

/-- Numbers of vertex sets: `n` parts of `2d` vertices, exactly `k` parts used. -/
theorem count (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) :
    (#((split n d hn).sets k) : ℝ) = d ^ k * System.ringValue n k := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← T_eq (split_isRing n d hn) hk, System.T,
    sum_congr rfl fun s hs ↦ show ∏ x ∈ s, (split n d hn).w x = (1 / d) ^ k by
      rw [← ((split n d hn).memS.mp hs).1]; exact prod_const _]
  rw [sum_const, nsmul_eq_mul, mul_left_comm, ← mul_pow, mul_one_div_cancel hd, one_pow, mul_one]

/-- The ring has exactly `2dⁿ` independent transversals. -/
theorem count_full (hn : 2 ≤ n) : #((split n d hn).sets n) = 2 * d ^ n := by
  have h := count n d hn le_rfl
  rw [← T_eq (split_isRing n d hn) le_rfl, T_full (split_isRing n d hn)] at h
  rw [mul_comm]
  exact_mod_cast h

end Ring
