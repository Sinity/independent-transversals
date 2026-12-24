module

public import Definitions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Real.Sqrt

/-!
# Free labels: further definitions

For a system with free labels of masses `z r > 0` let `Z` be the count, `Z_r` the count without row
`r`, `g_r = Z / Z_r` and `s_r = √(z_r ^ 2 + 4 * z_r)`. The four inequalities below are about one
system and one choice of the masses `z r`. The numbers are those of the paper "Two inequalities for
counting independent transversals".
-/

@[expose] public section

open Finset
open scoped Classical

/-- The larger root `t` of `t + 1 / t = z + 2`. -/
noncomputable def lam (z : ℝ) : ℝ := (z + 2 + √(z ^ 2 + 4 * z)) / 2

/-- `sinh (n * t) / sinh ((n + 1) * t)` for `lam z = exp t`. -/
noncomputable def sinhRatio (n : ℕ) (z : ℝ) : ℝ :=
  (lam z ^ n - (1 / lam z) ^ n) / (lam z ^ (n + 1) - (1 / lam z) ^ (n + 1))

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- The row graph without the edges at row `i`. -/
def withoutRow (G : SimpleGraph (Σ r, L r)) (i : R) : SimpleGraph R :=
  (rowGraph G).deleteEdges ((rowGraph G).incidenceSet i)

/-- Let row `s` be in one part of the rows other than `i`, connected through conflicts. The labels
of row `i` in conflict with a choice in this part have mass at most `1`. -/
def SmallParts (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  ∀ i s, s ≠ i → ∀ x, IsChoice G {r | r ≠ i ∧ (withoutRow G i).Reachable s r} x →
    ∑ a with ∃ r b, x r = some b ∧ G.Adj ⟨i, a⟩ ⟨r, b⟩, m ⟨i, a⟩ ≤ 1

/-- (6.1). In a ring with `n` rows and `z r = z` the mean mass of the blocked labels is
`2 * sinhRatio (n - 1) z`. -/
def RingIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  ∑ r, (2 - freeMean G m z 1 r) ≤ 2 * ∑ r, sinhRatio (Fintype.card R - 1) (z r)

/-- (6.4). The sum of `g_r - s_r ^ 2 / g_r` is at least `0`. -/
def PathIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
    (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r)))

/-- Some row has `g_r ≥ s_r`. -/
def GoodRow (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r)

/-- (6.7). The sum of `(Z ^ 2 - s_r ^ 2 * Z_r ^ 2 - 4) / Z_r` is at least `0`. -/
def SharpIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  0 ≤ ∑ r, (count G m z univ ^ 2 - (z r ^ 2 + 4 * z r) * count G m z (univ.erase r) ^ 2 - 4) /
    count G m z (univ.erase r)

/-- The label `v` lies in a block: any two labels of the block in different rows are in conflict,
and no label of the block has other partners. -/
def InBlock (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : Prop :=
  ∃ S : Set (Σ r, L r), v ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x.1 ≠ y.1 → G.Adj x y) ∧
    ∀ x ∈ S, ∀ y, y.1 ≠ x.1 → G.Adj x y → y ∈ S

/-- Every label has all its partners in one row or lies in a block. -/
def OneRowOrBlock (G : SimpleGraph (Σ r, L r)) : Prop :=
  ∀ v, (∀ u w, G.Adj v u → G.Adj v w → u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 = w.1) ∨ InBlock G v
