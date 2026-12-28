import Ring.FourEquality
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Three and four parts of a graph

A graph with `n` parts of `2d` vertices in which every vertex has at most `d` neighbours in other
parts. We count the independent sets of three or four vertices from different parts.
-/

open Finset

namespace Ring

open ExactRows

variable {V : Type} [Fintype V] [DecidableEq V] {n d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
  (part : V → Fin n)

/-- Independent sets of `k` vertices from different parts. -/
def transversals (k : ℕ) : Finset (Finset V) :=
  univ.filter fun s ↦ #s = k ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → part x ≠ part y ∧ ¬ H.Adj x y

/-- Neighbours in other parts. -/
def outside (x : V) : Finset V := univ.filter fun y ↦ H.Adj x y ∧ part x ≠ part y

/-- The graph as a system with equal weights. -/
noncomputable def system (hd : 0 < d) (hp : ∀ i, #(univ.filter (part · = i)) = 2 * d) :
    System V n where
  row := part
  w _ := 1 / d
  pos _ := by positivity
  mass i := by
    have : (d : ℝ) ≠ 0 := by positivity
    rw [← sum_filter, sum_const, hp, nsmul_eq_mul]
    push_cast
    field_simp
  edge x y := H.Adj x y ∧ part x ≠ part y
  sym h := ⟨h.1.symm, h.2.symm⟩
  cross h := h.2

variable {H part} (hd : 0 < d) (hp : ∀ i, #(univ.filter (part · = i)) = 2 * d)

omit [DecidableEq V] in
lemma load_system (x : V) : (system H part hd hp).load x = #(outside H part x) / d := by
  classical
  have : outside H part x = univ.filter ((system H part hd hp).edge x) := by
    ext y
    rw [outside, mem_filter, mem_filter]
    rfl
  rw [System.load, ← sum_filter, this, sum_congr rfl fun y _ ↦
    show (system H part hd hp).w y = 1 / d from rfl, sum_const, nsmul_eq_mul, mul_one_div]

lemma T_system (k : ℕ) :
    (system H part hd hp).T k = #(transversals H part k) / d ^ k := by
  rw [System.T, sum_congr rfl fun s hs ↦ show ∏ x ∈ s, (system H part hd hp).w x = (1 / d) ^ k by
    rw [← ((system H part hd hp).memS.mp hs).1]; exact prod_const _]
  rw [sum_const, nsmul_eq_mul, one_div_pow, mul_one_div]
  congr 3
  ext s
  rw [System.memS, transversals, mem_filter, and_iff_right (mem_univ s)]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy hxy
    exact ⟨(h hx hy hxy).1, fun e ↦ (h hx hy hxy).2 ⟨e, (h hx hy hxy).1⟩⟩
  · intro h x hx y hy hxy
    exact ⟨(h x hx y hy hxy).1, fun e ↦ (h x hx y hy hxy).2 e.1⟩

include hd hp

lemma scaled (hn : 3 ≤ n) : (3 * #(transversals H part 3) : ℝ) - 2 * n * (n - 2) * (2 * n - 5) * d ^ 3
    = 3 * d ^ 3 * ((system H part hd hp).T 3 - System.ringValue n 3) := by
  have h := value_three hn
  have : (d : ℝ) ≠ 0 := by positivity
  rw [T_system]
  field_simp
  linear_combination ((d : ℝ) ^ 3 / 2) * h

omit [DecidableEq V] [DecidableRel H.Adj] [Fintype V] hd hp in
lemma cast_value (hn : 3 ≤ n) : ((2 * n * (n - 2) * (2 * n - 5) * d ^ 3 : ℕ) : ℝ) =
    2 * n * (n - 2) * (2 * n - 5) * d ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 2 = m + 1 by omega, show 2 * (m + 3) - 5 = 2 * m + 1 by omega]
  push_cast
  ring

/-- **Three parts.** At least `2n(n-2)(2n-5)d³/3` independent sets on three parts. -/
theorem graph_three (hn : 3 ≤ n) (hdeg : ∀ x, #(outside H part x) ≤ d) :
    2 * n * (n - 2) * (2 * n - 5) * d ^ 3 ≤ 3 * #(transversals H part 3) := by
  have h := scaled (H := H) hd hp hn
  have h1 := (system H part hd hp).three hn fun x ↦ by
    rw [load_system, div_le_one (by positivity)]
    exact_mod_cast hdeg x
  rw [← Nat.cast_le (α := ℝ), cast_value hn]
  push_cast
  have : 0 ≤ 3 * (d : ℝ) ^ 3 * ((system H part hd hp).T 3 - System.ringValue n 3) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  linarith

/-- **Equality.** Every vertex has exactly `d` neighbours outside its part, all in one part. -/
theorem graph_three_eq_iff (hn : 3 ≤ n) (hdeg : ∀ x, #(outside H part x) ≤ d) :
    3 * #(transversals H part 3) = 2 * n * (n - 2) * (2 * n - 5) * d ^ 3 ↔
      ∀ x, #(outside H part x) = d ∧ ∃ i, ∀ y ∈ outside H part x, part y = i := by
  have hd' : (0 : ℝ) < d := by positivity
  have h := scaled (H := H) hd hp hn
  have h1 := three_eq_iff (G := system H part hd hp) hn fun x ↦ by
    rw [load_system, div_le_one hd']
    exact_mod_cast hdeg x
  have hw (x : V) : 0 < (system H part hd hp).w x := one_div_pos.mpr hd'
  rw [← Nat.cast_inj (R := ℝ), cast_value hn]
  push_cast
  rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, h1]
  constructor
  · rintro ⟨h2, h3⟩ x
    have h4 := h2 x (hw x)
    rw [load_system, div_eq_one_iff_eq hd'.ne'] at h4
    have h5 : #(outside H part x) = d := by exact_mod_cast h4
    obtain ⟨y, hy⟩ : (outside H part x).Nonempty := card_pos.mp (by omega)
    refine ⟨h5, part y, fun z hz ↦ ?_⟩
    exact h3 x z y (hw _) (hw _) (hw _) (mem_filter.mp hz).2 (mem_filter.mp hy).2
  · intro h2
    refine ⟨fun x _ ↦ ?_, fun x y z _ _ _ e f ↦ ?_⟩
    · rw [load_system, (h2 x).1, div_self hd'.ne']
    · obtain ⟨-, i, hi⟩ := h2 x
      exact (hi y (mem_filter.mpr ⟨mem_univ y, e⟩)).trans (hi z (mem_filter.mpr ⟨mem_univ z, f⟩)).symm

lemma scaled_four (hn : 4 ≤ n) :
    (6 * #(transversals H part 4) : ℝ) - n * (n - 3) * (2 * n - 5) * (2 * n - 7) * d ^ 4 =
      6 * d ^ 4 * ((system H part hd hp).T 4 - System.ringValue n 4) := by
  have h := value_four hn
  have : (d : ℝ) ≠ 0 := by positivity
  rw [T_system]
  field_simp
  linear_combination ((d : ℝ) ^ 4 / 4) * h

omit [DecidableEq V] [DecidableRel H.Adj] [Fintype V] hd hp in
lemma cast_value_four (hn : 4 ≤ n) :
    ((n * (n - 3) * (2 * n - 5) * (2 * n - 7) * d ^ 4 : ℕ) : ℝ) =
      n * (n - 3) * (2 * n - 5) * (2 * n - 7) * d ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 3 = m + 1 by omega, show 2 * (m + 4) - 5 = 2 * m + 3 by omega,
    show 2 * (m + 4) - 7 = 2 * m + 1 by omega]
  push_cast
  ring

/-- **Four parts.** At least `n(n-3)(2n-5)(2n-7)d⁴/6` independent sets on four parts. -/
theorem graph_four (hn : 5 ≤ n) (hdeg : ∀ x, #(outside H part x) ≤ d) :
    n * (n - 3) * (2 * n - 5) * (2 * n - 7) * d ^ 4 ≤ 6 * #(transversals H part 4) := by
  have h := scaled_four (H := H) hd hp (by omega)
  have h1 := four (G := system H part hd hp) hn fun x ↦ by
    rw [load_system, div_le_one (by positivity)]
    exact_mod_cast hdeg x
  rw [← Nat.cast_le (α := ℝ), cast_value_four (by omega)]
  push_cast
  have : 0 ≤ 6 * (d : ℝ) ^ 4 * ((system H part hd hp).T 4 - System.ringValue n 4) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  linarith

/-- **Equality.** Every vertex has exactly `d` neighbours outside its part, all in one part, and no part
has all its outside neighbours in a single part. -/
theorem graph_four_eq_iff (hn : 5 ≤ n) (hdeg : ∀ x, #(outside H part x) ≤ d) :
    6 * #(transversals H part 4) = n * (n - 3) * (2 * n - 5) * (2 * n - 7) * d ^ 4 ↔
      (∀ x, #(outside H part x) = d ∧ ∃ i, ∀ y ∈ outside H part x, part y = i) ∧
        ∀ i j, ∃ x, part x = i ∧ ∃ y ∈ outside H part x, part y ≠ j := by
  have hd' : (0 : ℝ) < d := by positivity
  have h := scaled_four (H := H) hd hp (by omega)
  have hl : ∀ x, (system H part hd hp).load x ≤ 1 := fun x ↦ by
    rw [load_system, div_le_one hd']
    exact_mod_cast hdeg x
  have h1 := four_eq_iff (G := system H part hd hp) hn hl
  have h2 := (three_eq_iff (G := system H part hd hp) (by omega) hl).symm.trans
    ((sub_eq_zero.symm.trans ⟨fun e ↦ by
      rw [← Nat.cast_inj (R := ℝ), cast_value (by omega)]
      have := scaled (H := H) hd hp (by omega)
      rw [e, mul_zero] at this
      push_cast
      linarith, fun e ↦ by
      rw [← Nat.cast_inj (R := ℝ), cast_value (by omega)] at e
      push_cast at e
      have := scaled (H := H) hd hp (by omega)
      rw [e, sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (by positivity)⟩).trans
    (graph_three_eq_iff (H := H) hd hp (by omega) hdeg))
  have hw (x : V) : 0 < (system H part hd hp).w x := one_div_pos.mpr hd'
  rw [← Nat.cast_inj (R := ℝ), cast_value_four (by omega)]
  push_cast
  rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, h1, Tight, h2]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨x, y, -, -, a, b, c⟩
    exact ⟨x, a, y, mem_filter.mpr ⟨mem_univ y, b⟩, c⟩
  · rintro ⟨x, a, y, b, c⟩
    exact ⟨x, y, hw x, hw y, a, (mem_filter.mp b).2, c⟩

end Ring
