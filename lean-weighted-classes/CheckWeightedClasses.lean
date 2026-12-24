module

public import WeightedClasses.Core
public import WeightedClasses.Weights
public import WeightedClasses.Classes

/-!
# A core of arbitrary rows, weights, matchings and conflict components

The rows are the elements of a finite type `R`, and row `r` has the labels `L r`.
One label is chosen in every row. Two labels of different rows are in conflict if they are adjacent
in a graph `G`; edges inside a row play no role. The statements use Mathlib only.
-/

@[expose] public section

namespace CheckWeightedClasses

open Finset
open scoped Classical

/-- The choices of one label in every row without conflicts. -/
noncomputable def transversals {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) : Finset (∀ r, L r) :=
  {x | ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- **A core of arbitrary rows.** Every label of row `j` has at most `D j i * d` neighbours in row
`i`. The rows in `M` alone have at least `2 * d ^ #M` transversals. For a row `i` outside `M` let `e`
be the sum of `D j i` over the rows `j` in `M`, and `f` the sum over the other rows `j` outside `M`.
If `e + f < 2` and one of the two inequalities holds, depending on `f`, then all rows together have
at least `2 * d ^ n` transversals. -/
theorem core {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) {d : ℕ} (rows : ∀ r, Fintype.card (L r) = 2 * d)
    {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    {M : Finset R}
    (inner : 2 * d ^ #M ≤ #(transversals (L := fun r : M => L r) (G.comap fun v => ⟨v.1, v.2⟩)))
    {e f : R → ℝ} (he : ∀ i ∉ M, ∑ j ∈ M, D j i = e i)
    (hf : ∀ i ∉ M, ∑ j ∈ Mᶜ with j ≠ i, D j i = f i)
    (le_one : ∀ i ∉ M, ∀ j ∉ M, j ≠ i → D j i ≤ 1) (lt_two : ∀ i ∉ M, e i + f i < 2)
    (small : ∀ i ∉ M, f i ≤ 1 → 1 ≤ (2 - e i) * (2 - e i - f i))
    (large : ∀ i ∉ M, 1 < f i →
      1 ≤ (2 - e i) ^ 2 * (2 - e i - f i) ^ 2 * (1 - e i) * (3 - e i - f i)) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  WeightedClasses.two_mul_le_of_core G rows nonneg links inner he hf le_one lt_two small large

/-- **The core can be any set of one to seven rows**, if every label has at most `d` conflicts. -/
theorem core_seven {R : Type} [Fintype R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) {d : ℕ} (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    {M : Finset R} (nonempty : M.Nonempty) (few : #M ≤ 7)
    {e f : R → ℝ} (he : ∀ i ∉ M, ∑ j ∈ M, D j i = e i)
    (hf : ∀ i ∉ M, ∑ j ∈ Mᶜ with j ≠ i, D j i = f i)
    (le_one : ∀ i ∉ M, ∀ j ∉ M, j ≠ i → D j i ≤ 1) (lt_two : ∀ i ∉ M, e i + f i < 2)
    (small : ∀ i ∉ M, f i ≤ 1 → 1 ≤ (2 - e i) * (2 - e i - f i))
    (large : ∀ i ∉ M, 1 < f i →
      1 ≤ (2 - e i) ^ 2 * (2 - e i - f i) ^ 2 * (1 - e i) * (3 - e i - f i)) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  WeightedClasses.two_mul_le_of_core G rows nonneg links
    (WeightedClasses.core_of_le_seven G rows degree nonempty few) he hf le_one lt_two small large

/-- A finite graph is perfect if every induced subgraph has a colouring with as many colours as its
largest clique has vertices. -/
def Perfect {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ U : Set V, (K.induce U).chromaticNumber = (K.induce U).cliqueNum

/-- The mass of the neighbours of the label `v` in row `j`. -/
noncomputable def massIn {R : Type*} {L : R → Type*} [∀ r, Fintype (L r)] (m : (Σ r, L r) → ℝ)
    (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) (j : R) : ℝ :=
  ∑ a, if G.Adj v ⟨j, a⟩ then m ⟨j, a⟩ else 0

/-- **Weights.** Every row has mass `2`, the conflicts of every label have mass at most `1`, and `G`
with every row made a clique is perfect. Let `e` be the mass of all conflicts, and `S` the sum of
`m v * ℓ * (1 - ℓ)` over all labels `v` and all other rows, where `ℓ` is the mass of the neighbours of
`v` there. If the labels also have weights `w > 0`, the weight of all transversals is at least
`2 ^ (n - e + S / 6)` times the product of the geometric means of the weights in the rows. -/
theorem perfect_weights {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m w : (Σ r, L r) → ℝ}
    (perfect : Perfect (G ⊔ SimpleGraph.fromRel fun u v => u.1 = v.1))
    (mass_nonneg : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ j with j ≠ v.1, massIn m G v j ≤ 1) (weight_pos : ∀ v, 0 < w v) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) - (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j) / 2 +
      (∑ v, m v * ∑ j with j ≠ v.1, massIn m G v j * (1 - massIn m G v j)) / 6) *
        ∏ v, w v ^ (m v / 2) ≤ ∑ x ∈ transversals G, ∏ r, m ⟨r, x r⟩ * w ⟨r, x r⟩ :=
  WeightedClasses.perfect_weights perfect mass_nonneg mass load weight_pos

/-- **The capacity bound for matchings.** The rows of `p` have sum `1` and its columns sum at most `1`.
The weights `w` are nonnegative, and positive where `p` is. The weight of all choices of different
columns, one for every row, is at least `∏ (w / p) ^ p` times a factor for every column. With
`g u = -(1 - u) * log (1 - u)` its logarithm is `g s - ∑ g (p i j)`, where `s` is the sum of the
column. -/
theorem capacity {ι J : Type*} [Fintype ι] [Fintype J] {p w : ι → J → ℝ} (nonneg : ∀ i j, 0 ≤ p i j)
    (row : ∀ i, ∑ j, p i j = 1) (column : ∀ j, ∑ i, p i j ≤ 1) (weight_nonneg : ∀ i j, 0 ≤ w i j)
    (weight_pos : ∀ i j, p i j ≠ 0 → w i j ≠ 0) :
    Real.exp (∑ j, (Real.negMulLog (1 - ∑ i, p i j) - ∑ i, Real.negMulLog (1 - p i j))) *
      ∏ i, ∏ j, (w i j / p i j) ^ p i j ≤
        ∑ f : ι → J with Function.Injective f, ∏ i, w i (f i) :=
  WeightedClasses.capacity' nonneg row column weight_nonneg weight_pos

/-- **Weighted matchings.** If moreover every column with three or more entries has sum at most
`3 / 4`, the bound is `2 ^ (1 - k) * ∏ (w / p) ^ p` for `k` rows. -/
theorem matchings {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] {p w : ι → J → ℝ}
    (nonneg : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (column : ∀ j, ∑ i, p i j ≤ 1)
    (large : ∀ j, 3 ≤ #{i | p i j ≠ 0} → ∑ i, p i j ≤ 3 / 4) (weight_nonneg : ∀ i j, 0 ≤ w i j)
    (weight_pos : ∀ i j, p i j ≠ 0 → w i j ≠ 0) :
    2 * ∏ i, ∏ j, (w i j / p i j) ^ p i j ≤
      2 ^ Fintype.card ι * ∑ f : ι → J with Function.Injective f, ∏ i, w i (f i) :=
  WeightedClasses.matchings nonneg row column large weight_nonneg weight_pos

/-- **Conflict components, with weights.** Two neighbours of a label in different rows are always
adjacent. Every row has mass `2`, and the conflicts of every label have mass at most `1`. Then the
weight of all transversals is at least twice the product of the geometric means of the weights. -/
theorem components_weights {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*}
    [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)} {m w : (Σ r, L r) → ℝ}
    (links : ∀ v a b, a.1 ≠ v.1 → b.1 ≠ v.1 → a.1 ≠ b.1 → G.Adj v a → G.Adj v b → G.Adj a b)
    (mass_nonneg : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u ≤ 1) (weight_pos : ∀ v, 0 < w v) :
    2 * ∏ v, w v ^ (m v / 2) ≤ ∑ x ∈ transversals G, ∏ r, m ⟨r, x r⟩ * w ⟨r, x r⟩ :=
  WeightedClasses.components_weights links mass_nonneg mass load weight_pos

/-- **Conflict components.** The count: `2 * d` labels in every row, at most `d` conflicts for every
label. -/
theorem components {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {d : ℕ} (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (links : ∀ v a b, a.1 ≠ v.1 → b.1 ≠ v.1 → a.1 ≠ b.1 → G.Adj v a → G.Adj v b → G.Adj a b)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  WeightedClasses.components rows links degree

end CheckWeightedClasses

#print axioms CheckWeightedClasses.core
#print axioms CheckWeightedClasses.core_seven
#print axioms CheckWeightedClasses.perfect_weights
#print axioms CheckWeightedClasses.capacity
#print axioms CheckWeightedClasses.matchings
#print axioms CheckWeightedClasses.components_weights
#print axioms CheckWeightedClasses.components
