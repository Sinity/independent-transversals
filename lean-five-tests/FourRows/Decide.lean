import FourRows.Panel
import Mathlib.Data.Set.Card

/-! The coefficient region, the five tests that decide it, and why four cannot. -/

namespace FourRows

open Finset

section squares

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

/-- Each square contains four spanning paths. -/
theorem square_le {i j k l : Fin 4} (h : Distinct i j k l) :
    4 * q G i j k l ≤ p G i j k l + p G j k l i + p G k l i j + p G l i j k := by
  have h1 : Distinct j k l i := by revert i j k l; decide
  have h2 : Distinct k l i j := by revert i j k l; decide
  have h3 : Distinct l i j k := by revert i j k l; decide
  rw [← s_square G h, ← s_path G h, ← s_path G h1, ← s_path G h2, ← s_path G h3, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  rcases e01 G i j (f i) (f j) with a | a <;> rcases e01 G j k (f j) (f k) with b | b <;>
    rcases e01 G k l (f k) (f l) with c | c <;> rcases e01 G l i (f l) (f i) with g | g <;>
    rw [a, b, c, g] <;> norm_num

theorem four_squares : 4 * squares G ≤ paths G := by
  zify
  rw [squares_eq, paths_eq]
  have h1 := square_le G (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have h2 := square_le G (i := 0) (j := 1) (k := 3) (l := 2) (by decide)
  have h3 := square_le G (i := 0) (j := 2) (k := 1) (l := 3) (by decide)
  rw [p_symm G 2 3 0 1] at h1
  rw [p_symm G 1 3 2 0, p_symm G 3 2 0 1] at h2
  rw [p_symm G 0 2 1 3, p_symm G 1 3 0 2] at h3
  linarith

end squares

theorem missing_nonneg (G : Model) : 0 ≤ missing G := by
  have r0 := row_le G.rows G.deg (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have r1 := row_le G.rows G.deg (i := 1) (j := 0) (k := 3) (l := 2) (by decide)
  have r2 := row_le G.rows G.deg (i := 2) (j := 0) (k := 1) (l := 3) (by decide)
  have r3 := row_le G.rows G.deg (i := 3) (j := 0) (k := 1) (l := 2) (by decide)
  rw [n_symm _ 1 0] at r1
  rw [n_symm _ 2 0, n_symm _ 2 1] at r2
  rw [n_symm _ 3 0, n_symm _ 3 1, n_symm _ 3 2] at r3
  have es := edges_eq G.rows
  rw [Fintype.card_fin] at r0 r1 r2 r3
  push_cast at r0 r1 r2 r3
  unfold missing
  linarith

/-- The six nonnegative quantities whose combination is the slack of a query. -/
theorem quantities (G : Model) :
    (2 * triangles G.graph + squares G.graph : ℝ) ≤ value G ∧
    (paths G.graph + 3 * triangles G.graph : ℝ) ≤ mixed G.graph ∧
    (4 * squares G.graph : ℝ) ≤ paths G.graph ∧ (0 : ℝ) ≤ missing G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 2 * (triangles G.graph : ℤ) + squares G.graph ≤ value G :=
      bound G.rows G.deg (Fintype.card_fin 4)
    exact_mod_cast h
  · obtain ⟨a, b, c, g, e0, -, -, -, -, -, -, e1, -⟩ := core G.rows G.deg
    rw [e0] at e1
    exact_mod_cast e1
  · exact_mod_cast four_squares G.graph
  · exact_mod_cast missing_nonneg G

/-- The coefficient region. -/
def Region (a b c d e : ℝ) : Prop :=
  a ≤ 0 ∧ a + c ≤ 0 ∧ 3 * a + b ≤ 8 ∧ 4 * a + 4 * c + d ≤ 4 ∧ e ≤ 0

theorem holds_of_region {a b c d e : ℝ} (h : Region a b c d e) (G : Model) : Holds a b c d e G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨q1, q2, q3, q4⟩ := quantities G
  have t0 : (0 : ℝ) ≤ triangles G.graph := Nat.cast_nonneg _
  have z0 : (0 : ℝ) ≤ squares G.graph := Nat.cast_nonneg _
  unfold Holds
  linarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 q2),
    mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 q3), mul_nonneg (sub_nonneg.2 h3) t0,
    mul_nonneg (sub_nonneg.2 h4) z0, mul_nonneg (neg_nonneg.2 h5) q4]

theorem holds_iff_of_stats {a b c d e : ℝ} {G : Model} {P k t h z l : ℤ}
    (hs : stats G = (P, k, t, h, z, l)) :
    Holds a b c d e G ↔ a * k + b * t + c * h + d * z + e * l ≤ P := by
  simp only [stats, Prod.mk.injEq] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  rw [Holds, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  push_cast
  rfl

theorem region_of_tests {a b c d e : ℝ} (h : ∀ i, Holds a b c d e (test i)) :
    Region a b c d e := by
  have h0 := (holds_iff_of_stats stats0).1 (h 0)
  have h1 := (holds_iff_of_stats stats1).1 (h 1)
  have h2 := (holds_iff_of_stats stats2).1 (h 2)
  have h3 := (holds_iff_of_stats stats3).1 (h 3)
  have h4 := (holds_iff_of_stats stats4).1 (h 4)
  push_cast at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Coefficient theorem.** The inequality `a k + b t + c h + d z + e l ≤ 4 P` holds on every
graph in the model exactly when the coefficients lie in the region. -/
theorem panel (a b c d e : ℝ) : (∀ G : Model, Holds a b c d e G) ↔ Region a b c d e :=
  ⟨fun h => region_of_tests fun i => h (test i), fun h G => holds_of_region h G⟩

/-- **Five graphs decide every query.** -/
theorem five_decide (a b c d e : ℝ) :
    (∀ G : Model, Holds a b c d e G) ↔ ∀ i, Holds a b c d e (test i) :=
  ⟨fun h i => h (test i), fun h G => holds_of_region (region_of_tests h) G⟩

/-- The query with five prescribed slacks. -/
def Query (s : Fin 5 → ℝ) (G : Model) : Prop :=
  Holds (-s 0) (8 + 3 * s 0 - s 2) (s 0 - s 1) (4 + 4 * s 1 - s 3) (-s 4) G

/-- The five quantities `k - 3 t - h, h - 4 z, t, z, l`. -/
def coord (G : Model) : Fin 5 → ℝ
  | 0 => mixed G.graph - 3 * triangles G.graph - paths G.graph
  | 1 => paths G.graph - 4 * squares G.graph
  | 2 => triangles G.graph
  | 3 => squares G.graph
  | 4 => missing G

theorem coord_nonneg (G : Model) (i : Fin 5) : 0 ≤ coord G i := by
  obtain ⟨-, q2, q3, q4⟩ := quantities G
  fin_cases i
  · change (0 : ℝ) ≤ mixed G.graph - 3 * triangles G.graph - paths G.graph; linarith
  · change (0 : ℝ) ≤ paths G.graph - 4 * squares G.graph; linarith
  · exact Nat.cast_nonneg (α := ℝ) _
  · exact Nat.cast_nonneg (α := ℝ) _
  · exact q4

theorem query_false {s : Fin 5 → ℝ} {G : Model} (h : ¬ Query s G) :
    ∑ i, s i * coord G i < 0 := by
  obtain ⟨q1, -⟩ := quantities G
  simp only [Query, Holds, not_le] at h
  simp only [Fin.sum_univ_five, coord]
  linarith

/-- One slack is minus one, the others are one. -/
def probe (i j : Fin 5) : ℝ := if j = i then -1 else 1

theorem probe_large {i : Fin 5} {G : Model} (h : ¬ Query (probe i) G) (j : Fin 5) (hj : j ≠ i) :
    coord G j < coord G i := by
  have h1 := query_false h
  have h2 : ∑ x, probe i x * coord G x = ∑ x ∈ univ.erase i, coord G x - coord G i := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun x hx => by
      rw [probe, ite_eq_right (ne_of_mem_erase hx), one_mul]]
    simp [probe]; ring
  have h3 : coord G j ≤ ∑ x ∈ univ.erase i, coord G x :=
    single_le_sum (fun x _ => coord_nonneg G x) (mem_erase.2 ⟨hj, mem_univ j⟩)
  linarith

theorem probe_fails (i : Fin 5) : ¬ ∀ G : Model, Query (probe i) G := by
  intro h
  obtain ⟨h0, h1, h2, h3, h4⟩ := (panel ..).1 h
  fin_cases i <;> simp [probe] at h0 h1 h2 h3 h4 <;> linarith

/-- **Four graphs never suffice.** Any set of graphs that decides every query by testing the
inequality on its members has at least five elements. -/
theorem five_needed (W : Set Model)
    (hW : ∀ a b c d e : ℝ, (∀ G ∈ W, Holds a b c d e G) → ∀ G : Model, Holds a b c d e G) :
    5 ≤ W.encard := by
  have key : ∀ i, ∃ G ∈ W, ¬ Query (probe i) G := by
    intro i
    by_contra hc
    push Not at hc
    exact probe_fails i (hW _ _ _ _ _ hc)
  choose g hg hq using key
  have inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h1 := probe_large (hq i) j (Ne.symm hne)
    have h2 := probe_large (hq j) i hne
    rw [hij] at h1
    exact lt_asymm h1 h2
  have h1 : (Set.range g).encard = 5 := by
    rw [← Set.image_univ, inj.encard_image]; simp
  rw [← h1]
  exact Set.encard_le_encard (Set.range_subset_iff.2 hg)

end FourRows
