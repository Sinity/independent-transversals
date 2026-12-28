import FourRows.Main

/-! Five graphs decide every inequality `a k + b t + c h + d z + e l ≤ 4 P`. -/

namespace FourRows

open Finset

/-- Four rows of four vertices, edges between different rows, maximum degree two. -/
structure Model where
  graph : SimpleGraph (Fin 4 × Fin 4)
  dec : DecidableRel graph.Adj
  rows : Rows graph
  deg : ∀ v, graph.degree v ≤ 2

attribute [instance] Model.dec

/-- The graph with a given list of edges. -/
def ofList (L : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) : SimpleGraph (Fin 4 × Fin 4) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ L

instance (L : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) : DecidableRel (ofList L).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)))

/-- `(0101)(0212)(0313)(2323)` -/
def edges0 : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (0, 0)), ((0, 2), (2, 0)),
   ((2, 0), (1, 2)), ((1, 2), (2, 1)), ((2, 1), (0, 2)), ((0, 3), (3, 0)), ((3, 0), (1, 3)),
   ((1, 3), (3, 1)), ((3, 1), (0, 3)), ((2, 2), (3, 2)), ((3, 2), (2, 3)), ((2, 3), (3, 3)),
   ((3, 3), (2, 2))]

/-- `(0303)(01320132)(1212)` -/
def edges1 : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((0, 0), (3, 0)), ((3, 0), (0, 1)), ((0, 1), (3, 1)), ((3, 1), (0, 0)), ((0, 2), (1, 0)),
   ((1, 0), (3, 2)), ((3, 2), (2, 0)), ((2, 0), (0, 3)), ((0, 3), (1, 1)), ((1, 1), (3, 3)),
   ((3, 3), (2, 1)), ((2, 1), (0, 2)), ((1, 2), (2, 2)), ((2, 2), (1, 3)), ((1, 3), (2, 3)),
   ((2, 3), (1, 2))]

/-- `(012)(012)(0303)(123)(123)` -/
def edges2 : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((2, 0), (0, 0)), ((0, 1), (1, 1)), ((1, 1), (2, 1)),
   ((2, 1), (0, 1)), ((0, 2), (3, 0)), ((3, 0), (0, 3)), ((0, 3), (3, 1)), ((3, 1), (0, 2)),
   ((1, 2), (2, 2)), ((2, 2), (3, 2)), ((3, 2), (1, 2)), ((1, 3), (2, 3)), ((2, 3), (3, 3)),
   ((3, 3), (1, 3))]

/-- `(0132)(0132)(0303)(1212)` -/
def edges3 : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((0, 0), (1, 0)), ((1, 0), (3, 0)), ((3, 0), (2, 0)), ((2, 0), (0, 0)), ((0, 1), (1, 1)),
   ((1, 1), (3, 1)), ((3, 1), (2, 1)), ((2, 1), (0, 1)), ((0, 2), (3, 2)), ((3, 2), (0, 3)),
   ((0, 3), (3, 3)), ((3, 3), (0, 2)), ((1, 2), (2, 2)), ((2, 2), (1, 3)), ((1, 3), (2, 3)),
   ((2, 3), (1, 2))]

/-- `(0202)(0303)[1][1][1][1](2323)` -/
def edges4 : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((0, 0), (2, 0)), ((2, 0), (0, 1)), ((0, 1), (2, 1)), ((2, 1), (0, 0)), ((0, 2), (3, 0)),
   ((3, 0), (0, 3)), ((0, 3), (3, 1)), ((3, 1), (0, 2)), ((2, 2), (3, 2)), ((3, 2), (2, 3)),
   ((2, 3), (3, 3)), ((3, 3), (2, 2))]

theorem rows_of {L : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))} (h : ∀ x ∈ L, x.1.1 ≠ x.2.1) :
    Rows (ofList L) := by
  rintro u v ⟨-, h1 | h1⟩
  · exact h _ h1
  · exact (h _ h1).symm

/-- Adjacency read from the bits of a number. This is used only to evaluate the tests. -/
def bit (A : ℕ) (i j : Fin 4) (a b : Fin 4) : Bool :=
  A.testBit (16 * (4 * i.val + a.val) + (4 * j.val + b.val))

def table : Fin 5 → ℕ
  | 0 => 0xc000c0000880088c000c0000044004430000300000300033000030000300030
  | 1 => 0x22001100003000300c000c0800440080c000c00800840040120021030003000
  | 2 => 0x8800440000c000c808040400022001188004400020201013000300002200110
  | 3 => 0xc000c0220011000c000c0200210010c000c0020021001c000c00002200110
  | 4 => 0xc000c00000c000cc000c0000003000300000000000000003000300003000300

theorem table0 : ∀ i a j b, (ofList edges0).Adj (i, a) (j, b) ↔ bit (table 0) i j a b := by
  decide +kernel

theorem table1 : ∀ i a j b, (ofList edges1).Adj (i, a) (j, b) ↔ bit (table 1) i j a b := by
  decide +kernel

theorem table2 : ∀ i a j b, (ofList edges2).Adj (i, a) (j, b) ↔ bit (table 2) i j a b := by
  decide +kernel

theorem table3 : ∀ i a j b, (ofList edges3).Adj (i, a) (j, b) ↔ bit (table 3) i j a b := by
  decide +kernel

theorem table4 : ∀ i a j b, (ofList edges4).Adj (i, a) (j, b) ↔ bit (table 4) i j a b := by
  decide +kernel

theorem deg_of {L : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))} {A : ℕ}
    (h : ∀ i a j b, (ofList L).Adj (i, a) (j, b) ↔ bit A i j a b)
    (hA : ∀ i a, ∑ j, ∑ b, (bit A i j a b).toNat ≤ 2) : ∀ v, (ofList L).degree v ≤ 2 := by
  rintro ⟨i, a⟩
  refine le_trans (le_of_eq ?_) (hA i a)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  cases hb : bit A i j a b <;> simp [h, hb]

/-- The five test graphs. -/
def test : Fin 5 → Model
  | 0 => ⟨ofList edges0, inferInstance, rows_of (by decide +kernel),
      deg_of table0 (by decide +kernel)⟩
  | 1 => ⟨ofList edges1, inferInstance, rows_of (by decide +kernel),
      deg_of table1 (by decide +kernel)⟩
  | 2 => ⟨ofList edges2, inferInstance, rows_of (by decide +kernel),
      deg_of table2 (by decide +kernel)⟩
  | 3 => ⟨ofList edges3, inferInstance, rows_of (by decide +kernel),
      deg_of table3 (by decide +kernel)⟩
  | 4 => ⟨ofList edges4, inferInstance, rows_of (by decide +kernel),
      deg_of table4 (by decide +kernel)⟩

/-- The quantity `P = I - 160 + 8 s - 2 (k - t)`. -/
def value (G : Model) : ℤ :=
  choices G.graph - 160 + 8 * edges G.graph - 2 * (mixed G.graph - triangles G.graph)

/-- The missing edges, `l` in the text. -/
def missing (G : Model) : ℤ := 16 - edges G.graph

/-- The queried inequality `a k + b t + c h + d z + e l ≤ 4 P` on one graph. -/
def Holds (a b c d e : ℝ) (G : Model) : Prop :=
  a * mixed G.graph + b * triangles G.graph + c * paths G.graph + d * squares G.graph
    + e * missing G ≤ 4 * value G

theorem stats_of {L : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))} {A : ℕ}
    (h : ∀ i a j b, (ofList L).Adj (i, a) (j, b) ↔ bit A i j a b) :
    e (ofList L) = fun i j a b => ((bit A i j a b).toNat : ℤ) := by
  funext i j a b
  cases hb : bit A i j a b <;> simp [e, h, hb]

/-- The vector `(4P, k, t, h, z, l)`. -/
def stats (G : Model) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (4 * value G, mixed G.graph, triangles G.graph, paths G.graph, squares G.graph, missing G)

theorem stats0 : stats (test 0) = (0, 4, 0, 0, 0, 0) := by
  have hr := (test 0).rows
  have hd := (test 0).deg
  have he : e (test 0).graph = fun i j a b => ((bit (table 0) i j a b).toNat : ℤ) :=
    stats_of table0
  simp only [stats, value, missing, choices_eq _ hr hd, opposites]
  push_cast
  simp only [links_eq, edges_eq hr, mixed_eq hr hd, triangles_eq _ hr, paths_eq, squares_eq,
    n, w, T, p, q, d, Fintype.card_fin]
  simp only [he]
  decide +kernel

theorem stats1 : stats (test 1) = (0, 8, 0, 8, 0, 0) := by
  have hr := (test 1).rows
  have hd := (test 1).deg
  have he : e (test 1).graph = fun i j a b => ((bit (table 1) i j a b).toNat : ℤ) :=
    stats_of table1
  simp only [stats, value, missing, choices_eq _ hr hd, opposites]
  push_cast
  simp only [links_eq, edges_eq hr, mixed_eq hr hd, triangles_eq _ hr, paths_eq, squares_eq,
    n, w, T, p, q, d, Fintype.card_fin]
  simp only [he]
  decide +kernel

theorem stats2 : stats (test 2) = (32, 12, 4, 0, 0, 0) := by
  have hr := (test 2).rows
  have hd := (test 2).deg
  have he : e (test 2).graph = fun i j a b => ((bit (table 2) i j a b).toNat : ℤ) :=
    stats_of table2
  simp only [stats, value, missing, choices_eq _ hr hd, opposites]
  push_cast
  simp only [links_eq, edges_eq hr, mixed_eq hr hd, triangles_eq _ hr, paths_eq, squares_eq,
    n, w, T, p, q, d, Fintype.card_fin]
  simp only [he]
  decide +kernel

theorem stats3 : stats (test 3) = (8, 8, 0, 8, 2, 0) := by
  have hr := (test 3).rows
  have hd := (test 3).deg
  have he : e (test 3).graph = fun i j a b => ((bit (table 3) i j a b).toNat : ℤ) :=
    stats_of table3
  simp only [stats, value, missing, choices_eq _ hr hd, opposites]
  push_cast
  simp only [links_eq, edges_eq hr, mixed_eq hr hd, triangles_eq _ hr, paths_eq, squares_eq,
    n, w, T, p, q, d, Fintype.card_fin]
  simp only [he]
  decide +kernel

theorem stats4 : stats (test 4) = (0, 0, 0, 0, 0, 4) := by
  have hr := (test 4).rows
  have hd := (test 4).deg
  have he : e (test 4).graph = fun i j a b => ((bit (table 4) i j a b).toNat : ℤ) :=
    stats_of table4
  simp only [stats, value, missing, choices_eq _ hr hd, opposites]
  push_cast
  simp only [links_eq, edges_eq hr, mixed_eq hr hd, triangles_eq _ hr, paths_eq, squares_eq,
    n, w, T, p, q, d, Fintype.card_fin]
  simp only [he]
  decide +kernel

end FourRows
