module

public import ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Clean samples

There are finitely many blocks, and each has `m` choices. A choice is a set of at most `k` points,
and a graph joins points of different blocks. We bound the weighted number of selections of one
choice from each block without adjacent points, if the sample has no short cycles.

The proof treats the blocks in batches, one colour after the other. The state before a batch is the
set `O` of the open blocks and a factor `M p` for every point `p`. The factor is `0` for dead
points, and otherwise the inverse of the probability that `p` is still alive.
-/

@[expose] public noncomputable section

namespace WeakLinks

open Finset Real ProductLaw
open scoped Classical

/-- Blocks `β : B` with the choices `(β, t)`, `t : Fin m`. The point `p` belongs to the choice
`home p`. -/
structure Sample (B V : Type) (m : ℕ) where
  home : V → B × Fin m
  graph : SimpleGraph V
  u : B × Fin m → ℝ
  θ : V → ℝ

namespace Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} (X : Sample B V m)

/-- The points of a choice. -/
def points (c : B × Fin m) : Finset V := {p | X.home p = c}

/-- The block of `z`, and the blocks joined to it at other points than `z`. -/
def zone (z : V) : Finset B :=
  {β | β = (X.home z).1 ∨ ∃ y p, y ≠ z ∧ (X.home y).1 = (X.home z).1 ∧ X.graph.Adj y p ∧
    (X.home p).1 = β}

/-- At most `k` points in a choice, weights at most `U`, degrees at most `(θ + η) m / 2`, and no
short cycles. -/
structure Clean (k : ℕ) (U η : ℝ) : Prop where
  card_points_le : ∀ c, #(X.points c) ≤ k
  abs_u_le : ∀ c, |X.u c| ≤ U
  θ_nonneg : ∀ p, 0 ≤ X.θ p
  θ_le_one : ∀ p, X.θ p ≤ 1
  apart : ∀ p q, X.graph.Adj p q → (X.home p).1 ≠ (X.home q).1
  degree_le : ∀ p, (#{q | X.graph.Adj p q} : ℝ) ≤ (X.θ p + η) * m / 2
  single : ∀ p q p' q', X.graph.Adj p q → X.graph.Adj p' q' → (X.home p).1 = (X.home p').1 →
    (X.home q).1 = (X.home q').1 → p = p' ∧ q = q'
  disjoint_zone : ∀ p z z', X.graph.Adj p z → X.graph.Adj p z' → z ≠ z' →
    Disjoint (X.zone z) (X.zone z')

/-- The average over the choices of a block. -/
def mean (f : B × Fin m → ℝ) (β : B) : ℝ := (∑ t, f (β, t)) / m

/-- The sum of `θ` over the points of a choice. -/
def load (c : B × Fin m) : ℝ := ∑ p ∈ X.points c, X.θ p

/-- The product of the factors of the points of a choice. -/
def mass (M : V → ℝ) (c : B × Fin m) : ℝ := ∏ p ∈ X.points c, M p

/-- `s` selects the point `p`, and the block of `p` is in `O`. -/
def Selected (O : Finset B) (s : B → Fin m) (p : V) : Prop :=
  (X.home p).1 ∈ O ∧ s (X.home p).1 = (X.home p).2

/-- The points that `s` selects in the blocks of `O` are alive, and no two are adjacent. -/
def Valid (O : Finset B) (M : V → ℝ) (s : B → Fin m) : Prop :=
  (∀ p, X.Selected O s p → M p ≠ 0) ∧
    ∀ p q, X.Selected O s p → X.Selected O s q → ¬X.graph.Adj p q

/-- The uniform law on the choices of every block. -/
def uniform (B : Type) (m : ℕ) : B → Fin m → ℝ := fun _ _ ↦ 1 / m

/-- The weight of all valid selections from the blocks of `O`, divided by `m` for each block. -/
def weight (O : Finset B) (M : V → ℝ) : ℝ :=
  expect (uniform B m) fun s ↦ if X.Valid O M s then exp (∑ β ∈ O, X.u (β, s β)) else 0

/-! ## One batch -/

variable (col : B → ℕ) (j : ℕ) (O : Finset B) (M : V → ℝ)

/-- The neighbours of `p` in blocks of colour `l`. -/
def nbrs (l : ℕ) (p : V) : Finset V := {z | X.graph.Adj p z ∧ col (X.home z).1 = l}

/-- The density of the law by which a block picks a choice. -/
def density (c : B × Fin m) : ℝ := X.mass M c / mean (X.mass M) c.1

/-- The laws of the picks in batch `j`. The picks of blocks of other colours are not used. -/
def pick (β : B) (t : Fin m) : ℝ := if col β = j then X.density M (β, t) / m else 1 / m

/-- A neighbour of `p` is picked in batch `j`. -/
def Hit (x : B → Fin m) (p : V) : Prop := ∃ z ∈ X.nbrs col j p, x (X.home z).1 = (X.home z).2

/-- The pick of the block `β` is adjacent to another pick. -/
def Dropped (x : B → Fin m) (β : B) : Prop := ∃ p ∈ X.points (β, x β), X.Hit col j x p

/-- The open blocks after batch `j`. -/
def nextOpen (x : B → Fin m) : Finset B := {β ∈ O | col β = j → X.Dropped col j x β}

/-- The factors after batch `j`. -/
def nextFactor (x : B → Fin m) (p : V) : ℝ :=
  if X.Hit col j x p then 0 else M p / (1 - prob (X.pick col j M) fun y ↦ X.Hit col j y p)

/-! ## The invariant -/

/-- A lower bound for the probability that a point is alive before batch `j`. -/
def level (η : ℝ) (K j : ℕ) : ℝ := 1 - (1 + 6 * η) * j / (2 * K)

/-- The functions whose averages are controlled. -/
def test : Fin 3 → B × Fin m → ℝ := ![fun _ ↦ 1, X.u, X.load]

/-- What holds before batch `j`. -/
structure Inv (k K : ℕ) (η : ℝ) : Prop where
  mem_open : ∀ β, j ≤ col β → β ∈ O
  nonneg : ∀ p, 0 ≤ M p
  le : ∀ p, M p ≤ level η K j ^ (-((X.θ p + 6 * η) / (1 + 6 * η)))
  zero_or_one_le : ∀ p, M p = 0 ∨ 1 ≤ M p
  mean : ∀ β i, |mean (fun c ↦ X.mass M c * X.test i c) β - Sample.mean (X.test i) β| ≤ η * j / K
  link : ∀ p l, j ≤ l → ∑ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, M q ≤
    #(X.nbrs col l p) + j / K * (η * m / K)
  dropped : ∀ p l, l < j →
    (#{z ∈ X.nbrs col l p | (X.home z).1 ∈ O} : ℝ) ≤ (2 * k + 2) * m / K ^ 2

end Sample

end WeakLinks
