module

public import PerfectRows.Main

/-!
# Independent transversals of systems with a perfect conflict graph

The rows are the elements of a finite type `R`, and row `r` has the labels `L r`. One label is chosen
in every row. Two labels of different rows are in conflict if they are adjacent in a graph `G`; edges
inside a row play no role. The graph `G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1` is `G` with every
row made a clique. It is perfect if in every induced subgraph the chromatic number is the size of the
largest clique. The number of rows is `n = Fintype.card R`. The statements use Mathlib only.
-/

@[expose] public section

namespace CheckPerfectRows

open Finset
open scoped Classical

/-- A finite graph is perfect if every induced subgraph has a colouring with as many colours as its
largest clique has vertices. -/
def Perfect {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ U : Set V, (K.induce U).chromaticNumber = (K.induce U).cliqueNum

section

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The choices of one label in every row without conflicts. -/
noncomputable def transversals (G : SimpleGraph (Σ r, L r)) : Finset (∀ r, L r) :=
  {x | ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- The mass of the neighbours of the label `v` in row `j`. -/
noncomputable def massIn (m : (Σ r, L r) → ℝ) (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (j : R) :
    ℝ := ∑ a, if G.Adj v ⟨j, a⟩ then m ⟨j, a⟩ else 0

/-- **Masses.** Every row has mass `2`, and the conflicts of every label have mass at most `1`. If
`e` is the mass of all conflicts and `S` the sum of `m v * ℓ * (1 - ℓ)` over all labels `v` and all
other rows, where `ℓ` is the mass of the neighbours of `v` there, then the weight of all transversals
is at least `2 ^ (n - e + S / 6)`. -/
theorem perfect_masses {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (mass_nonneg : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ j with j ≠ v.1, massIn m G v j ≤ 1) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) - (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 +
      (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6) ≤
        ∑ x ∈ transversals G, ∏ r, m ⟨r, x r⟩ :=
  PerfectRows.perfect_masses perfect mass_nonneg mass load

variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

/-- **The bound for graphs.** Every row has `2 * d` labels, and every label has at most `d`
conflicts. The first sum counts every conflict twice. In the second sum `k * (d - k)` is added for
every label and every other row, where `k` is the number of neighbours of the label in that row. -/
theorem perfect_graph (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (pos : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (2 * d : ℝ) ^ Fintype.card R *
      2 ^ (-((∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} : ℕ) / 2 / (d : ℝ) ^ 2) +
        (∑ v, ∑ j with j ≠ v.1, (#{a : L j | G.Adj v ⟨j, a⟩} : ℝ) *
          (d - #{a : L j | G.Adj v ⟨j, a⟩})) / d ^ 3 / 6) ≤ #(transversals G) :=
  PerfectRows.perfect_graph perfect pos rows degree

/-- **At least `d ^ n` transversals**, if every row has `2 * d` labels and every label has at most
`d` conflicts. -/
theorem perfect (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (rows : ∀ r, Fintype.card (L r) = 2 * d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #(transversals G) :=
  PerfectRows.pow_le_of_perfect perfect rows degree

/-- At least `2 * d ^ n` transversals if there are at most `(n - 1) * d ^ 2` conflicts. The sum
counts every conflict twice. -/
theorem perfect_few_conflicts (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (pos : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (conflicts : ∑ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} + 2 * d ^ 2 ≤ 2 * Fintype.card R * d ^ 2) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  PerfectRows.two_mul_le_of_edges perfect rows degree conflicts pos

end

/-- At least `2 * d ^ n` transversals if no label has more than `d / 2` neighbours in any one other
row. -/
theorem perfect_spread {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {d : ℕ}
    (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (rows : ∀ r, Fintype.card (L r) = 2 * d) (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (spread : ∀ v : Σ r, L r, ∀ j, j ≠ v.1 → 2 * #{a : L j | G.Adj v ⟨j, a⟩} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  PerfectRows.two_mul_le_of_spread perfect rows degree spread

end CheckPerfectRows

#print axioms CheckPerfectRows.perfect_masses
#print axioms CheckPerfectRows.perfect_graph
#print axioms CheckPerfectRows.perfect
#print axioms CheckPerfectRows.perfect_few_conflicts
#print axioms CheckPerfectRows.perfect_spread
