module

public import LayeredRows.Closed

/-!
# Rows filled in layers

The rows are the elements of a finite type `R`, and row `r` has the `2 * d` labels `L r`. One label is
chosen in every row. Two labels of different rows are in conflict if they are adjacent in a graph
`G`; edges inside a row play no role. Every label of row `j` has at most `D j i * d` neighbours in row
`i`. The statements use Mathlib only.
-/

@[expose] public section

namespace CheckLayeredRows

open Finset Real
open scoped Classical

/-- The choices of one label in every row without conflicts. -/
noncomputable def transversals {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) : Finset (∀ r, L r) :=
  {x | ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

/-- The contribution of a row with the links `e` from earlier layers and `f` from its own layer. -/
noncomputable def rowGain (e f : ℝ) : ℝ :=
  if f ≤ 1 then (log (2 - e) + log (2 - e - f)) / 2
  else log ((2 - e) * (2 - e - f)) / 3 + log ((1 - e) * (3 - e - f)) / 6

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- **Layers.** The rows are divided into layers. Let `e i` be the sum of `D j i` over the rows `j` in
earlier layers, and `f i` the sum over the other rows of the layer of `i`. -/
theorem layers (G : SimpleGraph (Σ r, L r)) {d : ℕ} (rows : ∀ r, Fintype.card (L r) = 2 * d)
    {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (layer : R → ℕ) {e f : R → ℝ} (he : ∀ i, ∑ j with layer j < layer i, D j i = e i)
    (hf : ∀ i, ∑ j with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i j, j ≠ i → layer j = layer i → D j i ≤ 1) (lt_two : ∀ i, e i + f i < 2) :
    (d : ℝ) ^ Fintype.card R * exp (∑ i, rowGain (e i) (f i)) ≤ #(transversals G) :=
  LayeredRows.layers G rows nonneg links layer he hf le_one lt_two

/-- **Layers after a core.** The same after a set `M` of rows that is filled first. The rows in `M`
alone have as many transversals as the first factor says, and `e i` includes the links from `M`. -/
theorem layers_core (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (M : Finset R) (layer : R → ℕ) {e f : R → ℝ}
    (he : ∀ i ∉ M, ∑ j ∈ M, D j i + ∑ j ∈ Mᶜ with layer j < layer i, D j i = e i)
    (hf : ∀ i ∉ M, ∑ j ∈ Mᶜ with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i ∉ M, ∀ j ∉ M, j ≠ i → layer j = layer i → D j i ≤ 1)
    (lt_two : ∀ i ∉ M, e i + f i < 2) :
    #(transversals (L := fun r : M => L r) (G.comap fun v => ⟨v.1, v.2⟩)) * (d : ℝ) ^ #Mᶜ *
      exp (∑ i ∈ Mᶜ, rowGain (e i) (f i)) ≤ #(transversals G) :=
  LayeredRows.layers_core G rows nonneg links M layer he hf le_one lt_two

/-- **The layers of a degenerate system.** If every nonempty set of rows contains a row whose links
from the others are at most `k`, there are layers with `e i + f i ≤ k` for every row `i`. They arise
when all such rows are removed again and again, the rows removed last coming first: a row in an
earlier layer than `l` has more than `k` links from the layers up to that of `l`. -/
theorem exists_layers {D : R → R → ℝ} {k : ℝ}
    (degenerate : ∀ A : Finset R, A.Nonempty → ∃ i ∈ A, ∑ j ∈ A with j ≠ i, D j i ≤ k) :
    ∃ layer : R → ℕ, (∀ i, ∑ j with j ≠ i ∧ layer j ≤ layer i, D j i ≤ k) ∧
      ∀ i l, layer i < layer l → k < ∑ j with j ≠ i ∧ layer j ≤ layer l, D j i :=
  LayeredRows.exists_layers degenerate

/-- **The closed form.** If `e i + f i ≤ k < 2` for every row, the bound depends only on the sums of
all `e i` and all `f i`. -/
theorem layers_closed (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (rows : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (layer : R → ℕ) {e f : R → ℝ} (he : ∀ i, ∑ j with layer j < layer i, D j i = e i)
    (hf : ∀ i, ∑ j with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i j, j ≠ i → layer j = layer i → D j i ≤ 1) {k : ℝ} (pos : 0 < k) (lt_two : k < 2)
    (le_k : ∀ i, e i + f i ≤ k) :
    (2 * d : ℝ) ^ Fintype.card R * ((2 - k) / 2) ^ ((∑ i, e i) / k) *
      (exp (rowGain 0 k) / 2) ^ ((∑ i, f i) / k) ≤ #(transversals G) :=
  LayeredRows.layers_closed G rows nonneg links layer he hf le_one pos lt_two le_k

end CheckLayeredRows

#print axioms CheckLayeredRows.layers
#print axioms CheckLayeredRows.layers_core
#print axioms CheckLayeredRows.exists_layers
#print axioms CheckLayeredRows.layers_closed
