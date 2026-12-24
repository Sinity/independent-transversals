module

public import FactorTwo.Count

/-!
# Where the factor 2 comes from: three classes of systems

The rows are the elements of a finite type `R`, and row `i` has the labels `L i`. One label is
chosen in every row. The statements use Mathlib only.

* `geometric_mean`, `hub`, `forest`: labels of different rows are in conflict if they are adjacent
  in a graph `G`, and every row has `2 * d` labels. Edges inside a row play no role.
* `geometric_mean_masses`, `hub_masses`, `forest_masses`: labels with masses and conflicts with
  strengths in `[0, 1]`.
-/

@[expose] public section

namespace CheckFactorTwo

open Finset
open scoped Classical

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ i, Fintype (L i)]

/-! ### Graphs -/

/-- The choices of one label in every row without conflicts. -/
noncomputable def transversals (G : SimpleGraph (Σ i, L i)) : Finset (∀ i, L i) :=
  {x | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- **The geometric mean**, (10.1), for at most three rows. Every label has at most `d` conflicts.
For a label `a` of row `r` let `N a` be the number of transversals that contain `a`. In every row
`r` the geometric mean of the `2 * d` numbers `N a` is at least `d ^ (n - 1)`, where `n` is the
number of rows. -/
theorem geometric_mean {G : SimpleGraph (Σ i, L i)} {d : ℕ}
    (rows : ∀ i, Fintype.card (L i) = 2 * d) (three : Fintype.card R ≤ 3)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (r : R) :
    (d ^ (Fintype.card R - 1)) ^ (2 * d) ≤ ∏ a, #{x ∈ transversals G | x r = a} :=
  FactorTwo.three_rows_graph rows three degree r

/-- **A hub with groups of at most two rows.** The rows other than `r` fall into groups of at most
two rows, without conflicts between different groups. A label of another row than `r` has at most
`d` conflicts, and a label of `r` has at most `d` conflicts with every group. Then the geometric
mean of the numbers `N a` for row `r` is at least `d ^ (n - 1)`, and there are at least `2 * d ^ n`
transversals. -/
theorem hub {G : SimpleGraph (Σ i, L i)} {d : ℕ} {ι : Type*}
    (rows : ∀ i, Fintype.card (L i) = 2 * d) (r : R) (group : R → ι)
    (small : ∀ k, #{i | i ≠ r ∧ group i = k} ≤ 2)
    (apart : ∀ u v, G.Adj u v → u.1 ≠ r → v.1 ≠ r → u.1 ≠ v.1 → group u.1 = group v.1)
    (degree : ∀ v, v.1 ≠ r → #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (degree_hub : ∀ (a : L r) k, #{u | u.1 ≠ r ∧ group u.1 = k ∧ G.Adj ⟨r, a⟩ u} ≤ d) :
    (d ^ (Fintype.card R - 1)) ^ (2 * d) ≤ ∏ a, #{x ∈ transversals G | x r = a} ∧
      2 * d ^ Fintype.card R ≤ #(transversals G) :=
  FactorTwo.hub_graph rows r group small apart degree degree_hub

/-- **Forests of rows.** All conflicts are between rows that are adjacent in a forest `H`, and a
label has at most `d` conflicts with every single other row. Then there are at least `2 * d ^ n`
transversals. -/
theorem forest [Nonempty R] {G : SimpleGraph (Σ i, L i)} {d : ℕ}
    (rows : ∀ i, Fintype.card (L i) = 2 * d) {H : SimpleGraph R} (acyclic : H.IsAcyclic)
    (link : ∀ u v, G.Adj u v → u.1 ≠ v.1 → H.Adj u.1 v.1)
    (degree : ∀ v j, j ≠ v.1 → #{b : L j | G.Adj v ⟨j, b⟩} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) :=
  FactorTwo.forest_graph rows acyclic link degree

/-! ### Masses and strengths

`m i a` is the mass of the label `a` of row `i`, and `c i j a b` is the strength of the conflict of
this label with the label `b` of row `j`. The values of `c` for `i = j` play no role in the counts.
The rows are ordered only to count every pair of rows once. A graph with `2 * d` labels in every row
is the case of masses `1 / d` and strengths `0` and `1`. -/

variable [LinearOrder R]

/-- The masses in every row have sum `2`, and the strengths are symmetric and in `[0, 1]`. -/
structure IsMassSystem (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ m i a
  sum_two : ∀ i, ∑ a, m i a = 2
  symm : ∀ i j a b, c i j a b = c j i b a
  zero_le : ∀ i j a b, 0 ≤ c i j a b
  le_one : ∀ i j a b, c i j a b ≤ 1

/-- The sum over all choices of the product of the masses and of the factors `1 - c`, one for every
pair of rows. -/
noncomputable def total (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) : ℝ :=
  ∑ x : ∀ i, L i, (∏ i, m i (x i)) * ∏ i, ∏ j, if i < j then 1 - c i j (x i) (x j) else 1

/-- The same sum over the choices with the label `a` in row `r`, without the mass of `a`. -/
noncomputable def totalThrough (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) (r : R) (a : L r) :
    ℝ :=
  ∑ x : ∀ i, L i with x r = a, (∏ i ∈ univ.erase r, m i (x i)) *
    ∏ i, ∏ j, if i < j then 1 - c i j (x i) (x j) else 1

/-- **The geometric mean**, (10.1), for at most three rows, with masses. In every row `r` the
geometric mean of `totalThrough`, with the masses as weights, is at least `1`. -/
theorem geometric_mean_masses {m : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ}
    (system : IsMassSystem m c) (three : Fintype.card R ≤ 3)
    (load : ∀ i a, ∑ j with j ≠ i, ∑ b, m j b * c i j a b ≤ 1) (r : R) :
    (∀ a, 0 < totalThrough m c r a) ∧ 0 ≤ ∑ a, m r a / 2 * Real.log (totalThrough m c r a) :=
  FactorTwo.three_rows_masses
    ⟨system.nonneg, system.sum_two, system.symm, system.zero_le, system.le_one⟩ three load r

/-- **A hub with groups of at most two rows**, with masses. -/
theorem hub_masses {m : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ} {ι : Type*}
    (system : IsMassSystem m c) (r : R) (group : R → ι)
    (small : ∀ k, #{i | i ≠ r ∧ group i = k} ≤ 2)
    (apart : ∀ i j, i ≠ r → j ≠ r → group i ≠ group j → ∀ a b, c i j a b = 0)
    (load : ∀ i ≠ r, ∀ a, ∑ j with j ≠ i, ∑ b, m j b * c i j a b ≤ 1)
    (load_hub : ∀ k a, ∑ j with j ≠ r ∧ group j = k, ∑ b, m j b * c r j a b ≤ 1) :
    (∀ a, 0 < totalThrough m c r a) ∧
      0 ≤ ∑ a, m r a / 2 * Real.log (totalThrough m c r a) ∧ 2 ≤ total m c :=
  FactorTwo.hub_masses
    ⟨system.nonneg, system.sum_two, system.symm, system.zero_le, system.le_one⟩ r group small apart
    load load_hub

/-- **Forests of rows**, with masses `m` and positive weights `w` on the labels: the weighted sum is
at least `2` times the product over the rows of the geometric means of the weights. -/
theorem forest_masses [Nonempty R] {m : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ}
    (system : IsMassSystem m c) {H : SimpleGraph R} (acyclic : H.IsAcyclic)
    (link : ∀ i j, ¬ H.Adj i j → ∀ a b, c i j a b = 0)
    (load : ∀ i j a, ∑ b, m j b * c i j a b ≤ 1) {w : ∀ i, L i → ℝ} (pos : ∀ i a, 0 < w i a) :
    0 < total (fun i a ↦ m i a * w i a) c ∧
      Real.log 2 + ∑ i, ∑ a, m i a / 2 * Real.log (w i a) ≤
        Real.log (total (fun i a ↦ m i a * w i a) c) :=
  FactorTwo.forest_masses
    ⟨system.nonneg, system.sum_two, system.symm, system.zero_le, system.le_one⟩ acyclic link load
    pos

end CheckFactorTwo

#print axioms CheckFactorTwo.geometric_mean
#print axioms CheckFactorTwo.hub
#print axioms CheckFactorTwo.forest
#print axioms CheckFactorTwo.geometric_mean_masses
#print axioms CheckFactorTwo.hub_masses
#print axioms CheckFactorTwo.forest_masses
