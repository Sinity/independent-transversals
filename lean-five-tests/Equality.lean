import FourRows.SixTests

/-! Equality in the margin `5/24` of the mixed class (Theorem 1.3 of the paper).
`margin_eq_iff` reduces it to `s = 8` and `D = 14`. `margin_sharp_two` is the second graph with
equality. The classification of the graphs with `D = 14` is not formalized. -/

namespace FourRows

open Finset

/-- Equality for `r = 3` holds exactly for eight edges and `m + 2 k = 14 + 4 t + h`. -/
theorem Mix.margin_eq_iff (X : Mix) (hr : X.r = 3) :
    X.P = X.T + X.Z - 6 * X.L + 5 / 24 ↔ edges X.graph = 8 ∧
      (opposites X.graph + 2 * mixed X.graph : ℤ) = 14 + 4 * triangles X.graph + paths X.graph := by
  have hs : (edges X.graph : ℝ) ≤ 4 * X.n := X.edges_le
  have hd := X.paths_le
  have ht : (0 : ℝ) ≤ triangles X.graph := Nat.cast_nonneg _
  have hb := X.margin
  rw [ite_eq_left hr] at hb
  rw [Mix.P_eq, Mix.T_eq, Mix.Z_eq, Mix.L_eq] at hb ⊢
  have hr' : (X.r : ℝ) = 3 := by rw [hr]; norm_num
  have hn : X.n = 2 := by have := X.total; omega
  have hn' : (X.n : ℝ) = 2 := by rw [hn]; norm_num
  have hm : (0 : ℝ) ≤ opposites X.graph := Nat.cast_nonneg _
  rw [hr'] at hb ⊢
  rw [hn'] at hs
  have es : edges X.graph ≤ 8 := by
    have : (edges X.graph : ℝ) ≤ 8 := by linarith
    exact_mod_cast this
  constructor
  · intro h
    have h1 : (3 * (opposites X.graph + 2 * mixed X.graph) + 118 : ℝ) =
        20 * edges X.graph + 3 * (4 * triangles X.graph + paths X.graph) := by linarith
    have h2 : 3 * (opposites X.graph + 2 * mixed X.graph) + 118 =
        20 * edges X.graph + 3 * (4 * triangles X.graph + paths X.graph) := by exact_mod_cast h1
    have h3 : paths X.graph + 3 * triangles X.graph ≤ mixed X.graph := by exact_mod_cast hd
    omega
  · rintro ⟨h1, h2⟩
    have h1' : (edges X.graph : ℝ) = 8 := by rw [h1]; norm_num
    have h2' : (opposites X.graph + 2 * mixed X.graph : ℝ) =
        14 + 4 * triangles X.graph + paths X.graph := by exact_mod_cast h2
    rw [h1']
    linarith

/-- `(0123)(0132)`: two four-cycles, vertices `(row, label)`. -/
def twoEdges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((2, 0), (3, 0)), ((3, 0), (0, 0)),
    ((0, 1), (1, 1)), ((1, 1), (3, 1)), ((3, 1), (2, 1)), ((2, 1), (0, 1))]

def twoGraph : SimpleGraph (Fin 4 × Fin 2) := SimpleGraph.fromRel fun u v => (u, v) ∈ twoEdges

instance : DecidableRel twoGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ twoEdges ∨ (v, u) ∈ twoEdges)))

def sharpTwo : Mix := ⟨2, 3, rfl, twoGraph, inferInstance, by unfold Rows; decide +kernel,
  by decide +kernel⟩

theorem margin_sharp_two :
    sharpTwo.r = 3 ∧ sharpTwo.P = sharpTwo.T + sharpTwo.Z - 6 * sharpTwo.L + 5 / 24 := by
  refine ⟨rfl, (Mix.margin_eq_iff sharpTwo rfl).2 ?_⟩
  change edges twoGraph = 8 ∧
    (opposites twoGraph + 2 * mixed twoGraph : ℤ) = 14 + 4 * triangles twoGraph + paths twoGraph
  have hk : mixed twoGraph = 8 := by decide +kernel
  have ht : triangles twoGraph = 0 := by
    rw [triangles_sorted twoGraph (show Rows twoGraph from sharpTwo.rows)]; decide +kernel
  have hh : paths twoGraph = 8 := by decide +kernel
  have hm : opposites twoGraph = 6 := by decide +kernel
  have he : edges twoGraph = 8 := by
    have := edges_eq sharpTwo.rows
    simp only [← links_eq] at this
    have h2 : links twoGraph 0 1 + links twoGraph 0 2 + links twoGraph 0 3
      + links twoGraph 1 2 + links twoGraph 1 3 + links twoGraph 2 3 = 8 := by decide +kernel
    change (edges twoGraph : ℤ) = links twoGraph 0 1 + links twoGraph 0 2
      + links twoGraph 0 3 + links twoGraph 1 2 + links twoGraph 1 3
      + links twoGraph 2 3 at this
    omega
  rw [hk, ht, hh, hm, he]
  norm_num

end FourRows

#check @FourRows.Mix.margin_eq_iff
#print axioms FourRows.Mix.margin_eq_iff
#check @FourRows.margin_sharp_two
#print axioms FourRows.margin_sharp_two
