import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Statistics of a graph on four rows. Vertices are pairs `(row, label)`. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All edges join different rows. -/
def Rows (G : SimpleGraph (Fin 4 × α)) : Prop := ∀ u v, G.Adj u v → u.1 ≠ v.1

variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

/-- Number of edges, `s` in the text. -/
def edges : ℕ := #G.edgeFinset

/-- Vertices seeing two distinct rows, `k` in the text. -/
def mixed : ℕ := #{v : Fin 4 × α | ∃ u w, G.Adj v u ∧ G.Adj v w ∧ u.1 ≠ w.1}

/-- Triangles, `t` in the text. -/
def triangles : ℕ := #(G.cliqueFinset 3)

/-- The rows of four vertices are pairwise distinct. -/
abbrev Distinct (i j k l : Fin 4) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

/-- Paths with three edges through all four rows, `h` in the text. The first endpoint lies in the
earlier row, so each unoriented path counts once. Chords are allowed. -/
def paths : ℕ := #{p : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) |
  (Distinct p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 ∧ p.1.1 < p.2.2.2.1) ∧
    G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2}

/-- Four-cycles through all four rows, `z` in the text. The walk starts in row zero and its second
vertex lies in an earlier row than its last, so each cycle counts once. -/
def squares : ℕ := #{p : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) |
  (Distinct p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 ∧ p.1.1 = 0 ∧ p.2.1.1 < p.2.2.2.1) ∧
    G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧ G.Adj p.2.2.2 p.1}

/-- Independent choices of one vertex per row, `I` in the text. -/
def choices : ℕ := #{f : Fin 4 → α | ∀ i j, ¬ G.Adj (i, f i) (j, f j)}

/-- Edges between two rows. -/
def links (i j : Fin 4) : ℕ := #{p : α × α | G.Adj (i, p.1) (j, p.2)}

/-- The sum `m` of products of opposite link counts. -/
def opposites : ℕ :=
  links G 0 1 * links G 2 3 + links G 0 2 * links G 1 3 + links G 0 3 * links G 1 2

end FourRows
