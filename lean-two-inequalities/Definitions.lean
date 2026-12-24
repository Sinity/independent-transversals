module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Systems of rows and their counts

There are finitely many rows `r : R`, and row `r` has the labels `L r`. The labels have masses at
least `0`, and every row has mass `2`. Two labels of different rows are in conflict if they are
adjacent in `G`; edges inside a row play no role. The labels in conflict with one label have total
mass at most `1`. Row `r` has one more label, `none`, of mass `z r` and without conflicts.
`count G m z A` is the sum, over all choices of one label in every row of `A` without a conflict, of
the product of the masses. So without free labels `Z = count G m 0 univ` and
`Z_r = count G m 0 (univ.erase r)`.
-/

@[expose] public section

section

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- Rows of mass 2; the labels in conflict with one label have mass at most 1. -/
structure IsSystem (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2
  conflicts : ∀ v : Σ r, L r, ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u ≤ 1

/-- Choices in the rows of `A` without conflicts; the rows outside `A` are empty. -/
def IsChoice (G : SimpleGraph (Σ r, L r)) (A : Finset R) (x : ∀ r, Option (L r)) : Prop :=
  (∀ r ∉ A, x r = none) ∧
    ∀ r s, r ≠ s → ∀ a b, x r = some a → x s = some b → ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩

/-- The product of the masses of a choice. -/
noncomputable def weight (m : (Σ r, L r) → ℝ) (z : R → ℝ) (A : Finset R)
    (x : ∀ r, Option (L r)) : ℝ :=
  ∏ r ∈ A, (x r).elim (z r) fun a ↦ m ⟨r, a⟩

/-- `Z(A)`. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) : ℝ :=
  ∑ x with IsChoice G A x, weight m z A x

/-- The mass of the conflicts between the rows `b` and `c`. -/
noncomputable def linkMass (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (b c : R) : ℝ :=
  ∑ a, ∑ a' with b ≠ c ∧ G.Adj ⟨b, a⟩ ⟨c, a'⟩, m ⟨b, a⟩ * m ⟨c, a'⟩

/-- The labels in the rows of `A`. The other rows are left out in `G.comap (rowsOf A)`. -/
def rowsOf (A : Finset R) (v : Σ r : {r // r ∈ A}, L r) : Σ r, L r := ⟨v.1, v.2⟩

/-- The count without free labels. -/
noncomputable def plainCount (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : ℝ :=
  ∑ x : ∀ r, L r with ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩, ∏ r, m ⟨r, x r⟩

/-- The sum of `Z / Z_r` is at least `2`. -/
def FirstInequality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  2 ≤ ∑ r, count G m 0 univ / count G m 0 (univ.erase r)

/-- All `Z_r` are positive, and the sum of `1 / Z_r` is at most `1`. -/
def SecondInequality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  (∀ r, 0 < count G m 0 (univ.erase r)) ∧ ∑ r, 1 / count G m 0 (univ.erase r) ≤ 1

/-- The mass of the labels of row `r` without a conflict with `x`. -/
noncomputable def freeMass (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (x : ∀ r, Option (L r)) (r : R) : ℝ :=
  ∑ a with ∀ s, s ≠ r → ∀ b, x s = some b → ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩, m ⟨r, a⟩

/-- The mean of `freeMass ^ k` over the choices in the other rows. -/
noncomputable def freeMean (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (k : ℕ) (r : R) : ℝ :=
  (∑ x with IsChoice G (univ.erase r) x, weight m z (univ.erase r) x * freeMass G m x r ^ k) /
    count G m z (univ.erase r)

/-- Rows with a conflict between them. -/
def rowGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph R :=
  SimpleGraph.fromRel fun r s ↦ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩

/-- The first inequality for all systems with at least one row. -/
def FirstForAll : Prop :=
  ∀ (n : ℕ) (L : Fin n → Type) [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
    (m : (Σ r, L r) → ℝ), 1 ≤ n → IsSystem G m → FirstInequality G m

/-- The second inequality for all systems. -/
def SecondForAll : Prop :=
  ∀ (n : ℕ) (L : Fin n → Type) [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
    (m : (Σ r, L r) → ℝ), IsSystem G m → SecondInequality G m

/-- The number of neighbours of `v`. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := #{w | G.Adj v w}

/-- The number of independent transversals of `n` rows of `2 * d` vertices. -/
noncomputable def transversalCount (n d : ℕ) (G : SimpleGraph (Fin n × Fin (2 * d))) : ℕ :=
  #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}

end

/-!
# Free labels: further definitions

For a system with free labels of masses `z r > 0` let `Z` be the count, `Z_r` the count without row
`r`, `g_r = Z / Z_r` and `s_r = √(z_r ^ 2 + 4 * z_r)`. The four inequalities below are about one
system and one choice of the masses `z r`. The numbers are those of the paper "Two inequalities for
counting independent transversals".
-/

section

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

end

/-!
# Rings of rows
-/

section

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [∀ r, Fintype (L r)]

/-- Without the labels of mass `0`, the rows `r 0, …, r (n - 1)` form a ring: every row is divided
into two halves of mass `1`, the second half of every row is in conflict with all of the first half
of the next row, and there are no other conflicts with labels of these rows. -/
def IsRing (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) {n : ℕ} (r : ZMod n → R) : Prop :=
  ∃ first : Set (Σ r, L r), (∀ k, ∑ a with ⟨r k, a⟩ ∈ first, m ⟨r k, a⟩ = 1) ∧
    ∀ k u v, u.1 = r k → v.1 ≠ u.1 → 0 < m u → 0 < m v →
      (G.Adj u v ↔ (u ∉ first ∧ v.1 = r (k + 1) ∧ v ∈ first) ∨
        (u ∈ first ∧ v.1 = r (k - 1) ∧ v ∉ first))

end
