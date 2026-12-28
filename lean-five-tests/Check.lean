import FourRows

#print FourRows.value
#print FourRows.Holds
#print FourRows.Region

#check @FourRows.choices_eq
#print axioms FourRows.choices_eq
#check @FourRows.edges_eq
#print axioms FourRows.edges_eq
#check @FourRows.row_le
#print axioms FourRows.row_le
#check @FourRows.opposite
#print axioms FourRows.opposite
#check @FourRows.core
#print axioms FourRows.core
#check @FourRows.four_squares
#print axioms FourRows.four_squares
#check @FourRows.link
#print axioms FourRows.link
#check @FourRows.link_pack
#print axioms FourRows.link_pack
#check @FourRows.link_le
#print axioms FourRows.link_le
#check @FourRows.price
#print axioms FourRows.price
#check @FourRows.three
#print axioms FourRows.three
#check @FourRows.saturated
#print axioms FourRows.saturated
#check @FourRows.finish
#print axioms FourRows.finish
#check @FourRows.arith0
#print axioms FourRows.arith0
#check @FourRows.arith
#print axioms FourRows.arith
#check @FourRows.bound
#print axioms FourRows.bound
#check @FourRows.missing_nonneg
#print axioms FourRows.missing_nonneg
#check @FourRows.quantities
#print axioms FourRows.quantities
#check @FourRows.holds_of_region
#print axioms FourRows.holds_of_region
#check @FourRows.stats0
#print axioms FourRows.stats0
#check @FourRows.stats1
#print axioms FourRows.stats1
#check @FourRows.stats2
#print axioms FourRows.stats2
#check @FourRows.stats3
#print axioms FourRows.stats3
#check @FourRows.stats4
#print axioms FourRows.stats4
#check @FourRows.region_of_tests
#print axioms FourRows.region_of_tests
#check @FourRows.panel
#print axioms FourRows.panel
#check @FourRows.five_decide
#print axioms FourRows.five_decide
#check @FourRows.coord_nonneg
#print axioms FourRows.coord_nonneg
#check @FourRows.query_false
#print axioms FourRows.query_false
#check @FourRows.probe_large
#print axioms FourRows.probe_large
#check @FourRows.probe_fails
#print axioms FourRows.probe_fails
#check @FourRows.five_needed
#print axioms FourRows.five_needed

namespace FourRows

theorem credit {l t m F : ℕ} (hl : l < 3) (ht : t < 6) (h3 : 3 * t ≤ 16 - l)
    (h0 : ¬ (l = 0 ∧ t = 0)) (p : (6 - l) * (16 - l) ≤ 2 * m + 2 * F + 3 * C l t) :
    32 ≤ m + F + 2 * t + 6 * l := by
  interval_cases l <;> interval_cases t <;> simp only [C] at p <;> omega

def slack (G : Model) (a b c d e : ℝ) : ℝ :=
  4 * (value G : ℝ) - (a * mixed G.graph + b * triangles G.graph + c * paths G.graph +
    d * squares G.graph + e * missing G)

def remainder (G : Model) : ℝ := (value G : ℝ) - 2 * triangles G.graph - squares G.graph

theorem decomposition (G : Model) (a b c d e : ℝ) :
    slack G a b c d e = 4 * remainder G - a * coord G 0 - (a + c) * coord G 1 +
      (8 - 3 * a - b) * coord G 2 + (4 - 4 * a - 4 * c - d) * coord G 3 - e * coord G 4 := by
  simp only [slack, remainder, coord]
  ring

theorem prescribed (G : Model) (s : Fin 5 → ℝ) :
    slack G (-s 0) (8 + 3 * s 0 - s 2) (s 0 - s 1) (4 + 4 * s 1 - s 3) (-s 4) =
      4 * remainder G + ∑ i, s i * coord G i := by
  rw [decomposition, Fin.sum_univ_five]
  ring

theorem fails_here (i : Fin 5) : ¬ Query (probe i) (test i) := by
  fin_cases i
  · change ¬ Query (probe 0) (test 0)
    rw [Query, holds_iff_of_stats stats0]
    norm_num [probe, Fin.ext_iff]
  · change ¬ Query (probe 1) (test 1)
    rw [Query, holds_iff_of_stats stats1]
    norm_num [probe, Fin.ext_iff]
  · change ¬ Query (probe 2) (test 2)
    rw [Query, holds_iff_of_stats stats2]
    norm_num [probe, Fin.ext_iff]
  · change ¬ Query (probe 3) (test 3)
    rw [Query, holds_iff_of_stats stats3]
    norm_num [probe, Fin.ext_iff]
  · change ¬ Query (probe 4) (test 4)
    rw [Query, holds_iff_of_stats stats4]
    norm_num [probe, Fin.ext_iff]

end FourRows

#check @FourRows.credit
#print axioms FourRows.credit
#check @FourRows.decomposition
#print axioms FourRows.decomposition
#check @FourRows.prescribed
#print axioms FourRows.prescribed
#check @FourRows.fails_here
#print axioms FourRows.fails_here
