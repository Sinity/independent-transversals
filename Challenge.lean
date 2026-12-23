module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Std

@[expose] public section

/-!
# Independent transversals at twice the maximum degree: statements

A graph of maximum degree at most `d` has its vertices partitioned into `n`
*parts* (rows) of `2d` vertices (labels). An *independent transversal* picks one
label in every row so that no two picked labels are adjacent. Haxell's theorem
says one exists. Cames van Batenburg, Haxell, Kang and Wdowinski (Conjecture 4
of arXiv:2611.21966), following Buys, Kang and Ozeki, conjecture that there are
always at least `2 d^n`; a ring of complete bipartite links attains this.
Where a hypothesis says `Nat.card (L r) = 2 * d`, the case `d = 0` also allows infinite
rows, and the bound is then trivial. For `0 < d` these rows are finite.

This file states, with `sorry`, every theorem that `comparator.json` checks
against the proofs in the module tree `IndependentTransversals`. Each
definition below is copied verbatim from the development.

* **Uniform count.** At least `(d/10)^n` independent transversals, and the same
  number inside every component of the graph whose vertices are the independent
  transversals and whose edges change a single row.
* **Sharp count in two special cases.** The conjectured `2 d^n` holds when every
  label has at most `δ d` neighbours in each other row, for an absolute `δ > 0`;
  and when every row contains `d` labels forming an independent set across rows.
* **Sharp count for further graphs.** `2 d^n` also holds when the conflicts lie in
  pieces of `2d` labels, each contained in a `d`-regular graph; when the groups of
  rows joined by dense links form a forest; when every row is linked to at most two
  others; when all rows but one form trees or components of at most three rows after
  contractions; when neighbours of a label in different rows are adjacent; when all but
  seven rows split into halves with nested neighbourhoods; and when the rows without a twin half
  form at most two groups joined by dense links.
* **Two labels.** For at most four rows, the numbers of independent transversals through two
  labels in different rows have a product of at least `d ^ (2 * n - 2)`.
* **Short rows.** A count for rows of at most `2d` labels if few labels are missing, and a count
  of the independent transversals through any one label.
* **Two labels in every row.** If the conflicts inside every set of rows have a sum of at most its
  size, the weighted count is at least `2`; the same for the solutions of 2-CNF formulas.
* **Small groups of rows.** A density on two related probability spaces with less information
  if many pairs are related; a bound for blocks of rows with weak links between them; and the count
  `2 d^n` for small groups of rows with weak links between them.
* **Average degrees.** For rows of about `c d` labels with average degree at most `d` and
  small local degrees, the asymptotic base of the count, which is best possible.
* **Coin inequality** behind the binary elimination step.
* **Degree two.** For `d = 2` the conjecture holds for every `n ≥ 1`, and for
  `n ≥ 3` equality holds exactly for the rings; the consequence for list
  colourings with four colours per vertex.
* **A prescribed label need not extend** in `d^(n-1)` ways.
-/

/-! ## The Left to Solve definitions -/

namespace OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- The degree of `v`, counted by filtering the finite vertex set. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

/-- The number of transversals that span no edges. -/
noncomputable def transversalCount (n d : ℕ)
    (G : SimpleGraph (Fin n × Fin (2 * d))) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin (2 * d) =>
    ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j))).card

end OMA.S_independent_transversals_count_at_twice_maximum_degree

/-! ## Arbitrary maximum degree `d` -/

namespace Transversals

open Finset
open scoped Classical
noncomputable section

/-- Labels: a row index and a position in the row. -/
abbrev V (n d : ℕ) := Fin n × Fin (2 * d)
/-- A partial choice: a set of labels (at most one per row in all uses below). -/
abbrev State (n d : ℕ) := Finset (V n d)

variable {n d : ℕ}

/-- Write label `v` into its row, replacing the previous choice there. -/
def put (X : State n d) (v : V n d) : State n d :=
  insert v (X.filter fun w => w.1 ≠ v.1)

/-- `v` has no neighbour among the chosen labels. -/
def Free (G : SimpleGraph (V n d)) (X : State n d) (v : V n d) : Prop :=
  ∀ w ∈ X, ¬G.Adj v w

/-- Choices with all `n` rows filled. -/
def full (F : Finset (State n d)) := F.filter fun X => X.card = n

end

open OMA.S_independent_transversals_count_at_twice_maximum_degree

variable {n d : ℕ}

/-- All independent choices with at most one vertex per row. -/
noncomputable def allStates (G : SimpleGraph (V n d)) : Finset (State n d) :=
  univ.filter fun X => Set.InjOn Prod.fst (X : Set (V n d)) ∧ ∀ v ∈ X, Free G X v

noncomputable section

/-- Reachability through full independent transversals. One step replaces
the label of one row, and may keep the same label. -/
inductive Joined (G : SimpleGraph (V n d)) (X : State n d) : State n d → Prop
  | start : X ∈ full (allStates G) → Joined G X X
  | move {Y : State n d} (v : V n d) :
      Joined G X Y → put Y v ∈ full (allStates G) → Joined G X (put Y v)

/-- The component of `X` among full independent transversals. -/
def component (G : SimpleGraph (V n d)) (X : State n d) : Finset (State n d) :=
  (full (allStates G)).filter (Joined G X)

/-- **Uniform count.** With `n ≥ 1` rows of `2d` labels and maximum degree at
most `d` there are at least `(d/10)^n` independent transversals. -/
theorem uniform_count_ten (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d) :
    ((d : ℝ) / 10)^n ≤ (transversalCount n d G : ℝ) := by
  sorry

/-- **Componentwise count.** The same lower bound holds for the independent
transversals reachable from any one of them by changing one row at a time. -/
theorem component_count_ten (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d)
    (X : State n d) (hX : X ∈ full (allStates G)) :
    ((d : ℝ) / 10)^n ≤ ((component G X).card : ℝ) := by
  sorry

/-- The uniform count with the weaker constant 20. -/
theorem uniform_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d) :
    ((d : ℝ) / 20)^n ≤ (transversalCount n d G : ℝ) := by
  sorry

/-- The componentwise count with the weaker constant 20. -/
theorem component_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d)
    (X : State n d) (hx : X ∈ full (allStates G)) :
    ((d : ℝ) / 20)^n ≤ ((component G X).card : ℝ) := by
  sorry

end

open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- **Sharp count under a local degree cutoff.** There is an absolute `δ > 0`
such that `2 d^n` independent transversals exist whenever, besides maximum
degree `d`, every label has at most `δ d` neighbours in every other row. -/
theorem sparse_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ (G : SimpleGraph (Fin n × Fin (2*d))), (∀ v, degree G v ≤ d) →
      (∀ v (i : Fin n), i ≠ v.1 →
        ((univ.filter fun x : Fin (2*d) => G.Adj v (i,x)).card : ℝ) ≤ δ*d) →
      2*d^n ≤ transversalCount n d G := by
  sorry

/-- **Independent halves.** If each row contains `d` labels and no two of
these labels in different rows conflict, there are at least `2 d^n`
independent transversals. -/
theorem independent_half_count (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hb : ∀ v, degree G v ≤ d)
    (halves : ∃ A : Fin n → Finset (Fin (2*d)), (∀ i, (A i).card = d) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    2*d^n ≤ transversalCount n d G := by
  sorry

noncomputable section

variable {ι : Type*} [LinearOrder ι]

/-- **Coin inequality.** For `a i, b i ≥ 0` with `a i + b i ≤ 1`, the product
over pairs of `1 - a i b j - b i a j` is at most
`∏ (1 - a i) + ∏ (1 - b i)`. -/
theorem coins (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, a i + b i ≤ 1) :
    (∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (1 - a i * b j - b i * a j)) ≤
      (∏ i ∈ s, (1 - a i)) + ∏ i ∈ s, (1 - b i) := by
  sorry

end

end Transversals

/-! ## Maximum degree two -/

noncomputable section
open Classical
namespace DegreeTwo

/-- Four labels per row. -/
abbrev Label := Fin 4
abbrev Vertex (R : Type) := R × Label
/-- A transversal: one label per row. -/
abbrev Choice (R : Type) := R → Label

/-- A conflict graph on rows `R` of four labels: symmetric, no edges inside a
row, at most two neighbours per label. -/
structure Graph (R : Type) where
  adj : Vertex R → Vertex R → Prop
  symm : ∀ {x y}, adj x y → adj y x
  cross : ∀ {x y}, adj x y → x.1 ≠ y.1
  cap : ∀ x, {y | adj x y}.ncard ≤ 2

variable {R : Type}

/-- The transversal spans no conflict. -/
def Legal (G : Graph R) (x : Choice R) : Prop :=
  ∀ i j, ¬ G.adj (i, x i) (j, x j)

/-- Number of independent transversals. -/
def count [Fintype R] (G : Graph R) : ℕ :=
  Fintype.card {x : Choice R // Legal G x}

/-- `σ` has a single orbit. -/
def Cyclic (σ : Equiv.Perm R) : Prop :=
  ∀ i j, ∃ k : ℕ, (σ^[k]) i = j

/-- A ring: rows in a cyclic order `σ`, each row split by `p` into a forward
pair and a backward pair, with complete links between facing pairs. -/
def Ring (G : Graph R) : Prop :=
  ∃ (σ : Equiv.Perm R) (p : R → (Label ≃ Bool × Fin 2)),
    Cyclic σ ∧ ∀ i j a b, G.adj (i,a) (j,b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- The bound `N ≥ 2 ^ (n + 1)`. -/
def Bound [Fintype R] (G : Graph R) : Prop :=
  2 ^ (Fintype.card R + 1) ≤ count G

/-- Equality in the bound. -/
def Sharp [Fintype R] (G : Graph R) : Prop :=
  count G = 2 ^ (Fintype.card R + 1)

/-- **Rings are sharp.** A ring on at least three rows has exactly `2 ^ (n + 1)` independent
transversals. -/
theorem ring_sharp {G : Graph R} [Fintype R] (hn : 3 ≤ Fintype.card R) (h : Ring G) : Sharp G := by
  sorry

variable [Fintype R]

/-- **The bound.** At least `2 ^ (n + 1)` independent transversals. -/
theorem bound [Nonempty R] (G : Graph R) : Bound G := by
  sorry

/-- **Equality.** With at least three rows the minimum is attained exactly by the rings. -/
theorem sharp_iff_ring (G : Graph R) (h3 : 3 ≤ Fintype.card R) : Sharp G ↔ Ring G := by
  sorry

/-- **The gap above the ring.** With at least three rows, a graph other than a ring has at least
`(1 + 2 ^ (-13)) * 2 ^ (n + 1)` independent transversals. -/
theorem gap (G : Graph R) (h3 : 3 ≤ Fintype.card R) (hG : ¬ Ring G) :
    (2 ^ 13 + 1) * 2 ^ (Fintype.card R + 1) ≤ 2 ^ 13 * count G := by
  sorry

open OMA.S_independent_transversals_count_at_twice_maximum_degree in
/-- The Left to Solve statement at `d = 2`. -/
theorem catalogue (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n × Fin (2 * 2)))
    (hdeg : ∀ v, degree G v ≤ 2) : 2 * 2 ^ n ≤ transversalCount n 2 G := by
  sorry

/-- The proper colourings of `G` with a colour from the list `L v` for every vertex `v`. -/
def ListColouring {C : Type} (G : SimpleGraph R) (L : R → Finset C) : Type :=
  {f : R → C // (∀ v, f v ∈ L v) ∧ ∀ v w, G.Adj v w → f v ≠ f w}

/-- **List colourings.** With lists of four colours, each colour of a vertex in the lists of at most
two neighbours, there are at least `2 ^ (n + 1)` proper colourings. -/
theorem listColouring_lower {C : Type} [Nonempty R] (G : SimpleGraph R) (L : R → Finset C)
    (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) ≤ Nat.card (ListColouring G L) := by
  sorry

/-- For at least three vertices there are more. -/
theorem listColouring_gt {C : Type} (G : SimpleGraph R) (L : R → Finset C)
    (h3 : 3 ≤ Fintype.card R) (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) < Nat.card (ListColouring G L) := by
  sorry

end DegreeTwo

end

/-! ## Conflicts inside pieces -/

namespace RegularPieces
open Classical

variable {R K : Type} [Fintype R] [Nonempty R] [Fintype K] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Separate pieces.** At least `2 * d ^ n` independent transversals if every piece satisfies one
of the three conditions. -/
theorem pieces_version (G : SimpleGraph (Σ r, L r)) (piece : (Σ r, L r) → K) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, {v | piece v = j}.ncard = 2 * d)
    (inside : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → piece u = piece v)
    (kinds : ∀ j,
      (∃ H : SimpleGraph (Σ r, L r),
        (∀ u v, piece u = j → piece v = j → u.1 ≠ v.1 → G.Adj u v → H.Adj u v) ∧
          ∀ u, piece u = j → {v | piece v = j ∧ H.Adj u v}.ncard = d) ∨
      ((∀ u, piece u = j → {v | v.1 ≠ u.1 ∧ G.Adj u v}.ncard ≤ d) ∧
        ((∀ u v w, piece u = j → u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 →
          G.Adj u v → G.Adj v w → ¬G.Adj u w) ∨ {r | ∃ a, piece ⟨r, a⟩ = j}.ncard ≤ 3))) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Regular pieces.** At least `2 * d ^ n` independent transversals if the edges between rows lie
in a `d`-regular graph that stays inside the pieces. -/
theorem regular_version (G H : SimpleGraph (Σ r, L r)) (piece : (Σ r, L r) → K) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, {v | piece v = j}.ncard = 2 * d)
    (contained : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → H.Adj u v)
    (inside : ∀ u v, H.Adj u v → piece u = piece v)
    (regular : ∀ u, {v | H.Adj u v}.ncard = d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end RegularPieces

/-! ## Rows linked to at most two others -/

namespace RingLinks
open Classical

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Maximum degree.** At least `2 * d ^ n` independent transversals if every row has at least
`2 * d` labels and is linked to at most two others, and every label has at most `d` neighbours in
other rows. -/
theorem degree_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Average degree.** The same if each row `r` sends at most `d * |L r|` edges to other rows. -/
theorem average_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (edges : ∀ r, {e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard ≤
      d * Fintype.card (L r)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Weights.** Independent labels, `w r a` being the probability of the label `a` in the row `r`.
The hypothesis `half` bounds the sum over the other rows `s` of the probability of an edge between
the labels chosen in `r` and `s`. -/
theorem weighted_version (G : SimpleGraph (Σ r, L r)) (w : ∀ r, L r → ℝ)
    (nonneg : ∀ r a, 0 ≤ w r a) (total : ∀ r, ∑ a, w r a = 1)
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (half : ∀ r, ∑ s ∈ Finset.univ.erase r, ∑ a, ∑ b,
      w r a * w s b * (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then 1 else 0) ≤ 1 / 2) :
    2 / 2 ^ Fintype.card R ≤ ∑ x : ∀ r, L r, (∏ r, w r (x r)) *
      (if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0) := by
  sorry

end RingLinks

/-! ## Rows joined by dense links -/

namespace DenseLinks

/-- **Dense links, general form.** `D` is any graph of dense links, and the edges between two
components of `D` run along the edges of a forest `T` on the components. -/
theorem dense_links_of_subgraph {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) ∧
      ∀ u, b ≤ {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (T : SimpleGraph D.ConnectedComponent) (forest : T.IsAcyclic)
    (links : ∀ u v, G.Adj u v → D.connectedComponentMk u.1 ≠ D.connectedComponentMk v.1 →
      T.Adj (D.connectedComponentMk u.1) (D.connectedComponentMk v.1)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Dense links.** `D` joins two rows if the least numbers of neighbours of their labels in the
other row add up to at least `d`. If the components of `D`, joined whenever `G` has an edge between
them, form a forest, then there are at least `2 * d ^ n` independent transversals. -/
theorem dense_links {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (forest : (SimpleGraph.fromRel fun c c' : D.ConnectedComponent ↦
      ∃ u v, D.connectedComponentMk u.1 = c ∧ D.connectedComponentMk v.1 = c' ∧
        G.Adj u v).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- The same bound if `D` has at most two components. -/
theorem dense_links_two_components {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (components : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

open scoped Classical in
/-- **Two rows.** If every element of two finite probability spaces is related to mass at least
`1 / 2` on the other side, some density supported on the relation has the right marginals, mean
square at most `2` and information at most `log 2`. -/
theorem two_rows {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (S : I → J → Prop) (rows : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (columns : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧
      ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤ 2 ∧
      ∑ i, ∑ j, μ i * ν j * f i j * Real.log (f i j) ≤ Real.log 2 := by
  sorry

end DenseLinks

/-! ## One free row, after contractions of the others -/

namespace OneFreeRow

section
variable {X : Type*}

/-- `𝒮'` arises from `𝒮` by contracting a complete link between two of its sets. -/
def Contracts (E : X → X → Prop) (d : ℕ) (𝒮 𝒮' : Set (Set X)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A ≠ B ∧ ∃ L ⊆ A, ∃ L' ⊆ B, L.ncard = d ∧ L'.ncard = d ∧
    (∀ x ∈ L, ∀ y ∈ L', E x y) ∧ 𝒮' = insert ((A \ L) ∪ (B \ L')) (𝒮 \ {A, B})

end

/-- The graph of the current rows. Two rows are joined if there is an edge between them. -/
def rowGraph {X : Type*} (E : X → X → Prop) (𝒮 : Set (Set X)) : SimpleGraph 𝒮 :=
  SimpleGraph.fromRel fun A B ↦ ∃ x ∈ A.1, ∃ y ∈ B.1, E x y

/-- The labels `u` and `v` are adjacent and lie in different rows. -/
def Linked {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : Prop :=
  u.1 ≠ v.1 ∧ G.Adj u v

/-- **One free row.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. The row `r₀` may be linked to all others in any way. If contracting complete links
between the other rows leads to rows whose graph has only components that have at most three rows or
are trees, then there are at least `2 * d ^ n` independent transversals. -/
theorem one_free_row {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | Linked G v u}.ncard ≤ d) (r₀ : R)
    (𝒮 : Set (Set (Σ r, L r)))
    (contractions : Relation.ReflTransGen (Contracts (Linked G) d)
      {A | ∃ r ≠ r₀, A = {v : Σ r, L r | v.1 = r}} 𝒮)
    (components : ∀ C : (rowGraph (Linked G) 𝒮).ConnectedComponent,
      C.supp.ncard ≤ 3 ∨ ((rowGraph (Linked G) 𝒮).induce C.supp).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Two labels.** There are at most four rows, every row has `2 * d` labels, and every label has
at most `d` neighbours in the other rows. For labels `x` and `y` in different rows, let `N` and `N'`
be the numbers of independent transversals through `x` and through `y`. Then
`d ^ (2 * n - 2) ≤ N * N'` and `2 * d ^ (n - 1) ≤ N + N'`. -/
theorem two_labels {R : Type*} [Fintype R] (rows : Fintype.card R ≤ 4) {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | Linked G v u}.ncard ≤ d) {i j : R} (hij : i ≠ j) (x : L i) (y : L j) :
    d ^ (2 * Fintype.card R - 2) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        * {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard ∧
    2 * d ^ (Fintype.card R - 1) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        + {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard := by
  sorry

end OneFreeRow

/-! ## Average degrees -/

namespace AverageDegree

/-- **Average degree.** Fix `c > 1` and `ε > 0`. If `r ≥ (c - δ) d`, the degrees in every row have
average at most `d`, and no label has more than `δ d` neighbours in one other row, then there are at
least `(d exp (I(c) - ε)) ^ n` independent transversals, where
`I(c) = c log c - (c - 1) log (c - 1) - 1`. Here `δ > 0` depends only on `c` and `ε`. -/
theorem average_degree_count (c ε : ℝ) (hc : 1 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n r : ℕ) (d : ℝ) (G : SimpleGraph (Fin n × Fin r)),
      0 < d → (c - δ) * d ≤ r →
      (∀ i, ∑ x, ({u | u.1 ≠ i ∧ G.Adj (i, x) u}.ncard : ℝ) ≤ d * r) →
      (∀ v j, j ≠ v.1 → ({y | G.Adj v (j, y)}.ncard : ℝ) ≤ δ * d) →
      (d * Real.exp (c * Real.log c - (c - 1) * Real.log (c - 1) - 1 - ε)) ^ n ≤
        {f : Fin n → Fin r | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}.ncard := by
  sorry

/-- **The base is best possible.** For all large `d` and `r = ⌈c d⌉` there are graphs with all
degrees equal to `d` and at most one neighbour in each row, for `n = k (d + 1)` rows and every `k`,
with at most `(d exp (I(c) + ε)) ^ n` independent transversals. -/
theorem average_degree_sharp (c ε : ℝ) (hc : 1 < c) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ,
      ∃ G : SimpleGraph ((Fin k × Fin (d + 1)) × Fin ⌈c * d⌉₊),
        (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧ (∀ v, {u | G.Adj v u}.ncard = d) ∧
        (∀ v j, {y | G.Adj v (j, y)}.ncard ≤ 1) ∧
        ({f : Fin k × Fin (d + 1) → Fin ⌈c * d⌉₊ |
            ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}.ncard : ℝ) ≤
          (d * Real.exp (c * Real.log c - (c - 1) * Real.log (c - 1) - 1 + ε)) ^
            (k * (d + 1)) := by
  sorry

end AverageDegree

/-! ## Neighbours in different rows are adjacent -/

namespace NoOverlap
open Classical

/-- **Neighbours in different rows are adjacent.** Every row has `2 * d` labels, and every label has
at most `d` neighbours in other rows. If any two neighbours of a label that lie in different rows,
and not in the row of that label, are adjacent, then there are at least `2 * d ^ n` independent
transversals. -/
theorem no_overlap {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (closed : ∀ u v w : Σ r, L r, u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 ≠ w.1 → G.Adj v u → G.Adj v w →
      G.Adj u w) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end NoOverlap

/-! ## Rows with a twin half -/

namespace TwinHalves

/-- **Rows with a twin half.** Every row has `2 * d` labels, and every label has at most `d`
neighbours in the other rows. For every row `r ∈ J`, the `d` labels in `A r` have the same
neighbours in the other rows, and no two of these halves are completely joined. `D` is a graph on
the rows outside `J`, whose edges are dense links: the least number of neighbours that a label of
one row has in the other, plus the same number with the roles exchanged, is at least `d`. If `D` has
at most two components, then there are at least `2 * d ^ n` independent transversals. -/
theorem twin_halves {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (J : Set R) (A : ∀ r, Set (L r)) (half : ∀ r ∈ J, (A r).ncard = d)
    (twins : ∀ r ∈ J, ∀ v ∈ A r, ∀ w ∈ A r, ∀ u : Σ r, L r, u.1 ≠ r →
      G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u)
    (apart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∃ v ∈ A r, ∃ w ∈ A s, ¬ G.Adj ⟨r, v⟩ ⟨s, w⟩)
    (D : SimpleGraph ↥Jᶜ)
    (dense : ∀ r s : ↥Jᶜ, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) ∧
      ∀ u, b ≤ {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (components : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- `twin_halves` when at most two rows lie outside `J`. -/
theorem twin_halves_all_but_two {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (J : Set R) (A : ∀ r, Set (L r)) (half : ∀ r ∈ J, (A r).ncard = d)
    (twins : ∀ r ∈ J, ∀ v ∈ A r, ∀ w ∈ A r, ∀ u : Σ r, L r, u.1 ≠ r →
      G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u)
    (apart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∃ v ∈ A r, ∃ w ∈ A s, ¬ G.Adj ⟨r, v⟩ ⟨s, w⟩)
    (others : Jᶜ.ncard ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end TwinHalves

/-! ## Small groups of rows with weak links between them -/

namespace WeakLinks

open Finset Real

open scoped Classical in
/-- **A density on two related probability spaces.** If every element of either space is related to
mass at least `1 / 2` of the other, and the unrelated pairs have mass `α`, then some density `f ≤ 4`
on the relation has the right marginals, information at most `log 2`, and information at most
`2 * log 2 - 1 + 4 * (1 - log 2) * α`. -/
theorem bounded_density {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (S : I → J → Prop) (rows : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (columns : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧ (∀ i j, f i j ≤ 4) ∧
      ∑ i, ∑ j, μ i * ν j * f i j * log (f i j) ≤ log 2 ∧
      ∑ i, ∑ j, μ i * ν j * f i j * log (f i j) ≤
        2 * log 2 - 1 + 4 * (1 - log 2) * ∑ i, ∑ j, μ i * ν j * (if S i j then 0 else 1) := by
  sorry

open scoped Classical in
/-- **Blocks of rows with weak links between them.** Row `r` lies in the block `b r`. The law `ν β`
chooses one label from each row of the block `β`. Every label has probability `1 / (2 d)`, and the
density with respect to independent uniform choices is at most `F`. Two adjacent labels may be
chosen together only if every label of either row has at most `δ d` neighbours in the other row; the
same holds for the rows of different blocks. The number of independent transversals is then at least
the exponential of the sum of the entropies, minus `1 - log 2` times the sum over the rows of the
average of `θ`, minus `ε` for each row. Here `θ d` is the number of neighbours of a label outside
its block. -/
theorem blocks_with_weak_links (k : ℕ) (F ε : ℝ) (_ : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R B : Type) [Fintype R] [Fintype B] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
      (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ), 0 < d →
      (∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) →
      (∀ β, Fintype.card {r // b r = β} ≤ k) →
      (∀ r s, b r ≠ b s → ∀ v, ({w | G.Adj (r, v) (s, w)}.ncard : ℝ) ≤ δ * d) →
      (∀ β x, 0 ≤ ν β x) → (∀ β, ∑ x, ν β x = 1) →
      (∀ β r v, ∑ x, (if x r = v then ν β x else 0) = 1 / (2 * d)) →
      (∀ β x, (2 * d) ^ Fintype.card {r // b r = β} * ν β x ≤ F) →
      (∀ β x, ν β x ≠ 0 → ∀ r s : {r // b r = β}, r ≠ s → G.Adj (r, x r) (s, x s) →
        (∀ v, ({w | G.Adj (r, v) (s, w)}.ncard : ℝ) ≤ δ * d) ∧
        ∀ w, ({v | G.Adj (s, w) (r, v)}.ncard : ℝ) ≤ δ * d) →
      exp (∑ β, ∑ x, negMulLog (ν β x)
        - (1 - log 2) * ∑ r, ∑ v : Fin (2 * d),
            1 / (2 * d) * ({u | b u.1 ≠ b r ∧ G.Adj (r, v) u}.ncard / d : ℝ)
        - ε * Fintype.card R) ≤
        {x : R → Fin (2 * d) | ∀ r s, r ≠ s → ¬ G.Adj (r, x r) (s, x s)}.ncard := by
  sorry

/-- **Small groups of rows with weak links between them.** For every `k` there is `δ > 0` such that
a graph with `n > k` rows of `2 * d` labels and maximum degree at most `d` has at least `2 * d ^ n`
independent transversals if the components of the graph `H` of the heavy links have at most `k`
rows, and the groups formed by the graph `D` of the dense links are joined by the other heavy links
as a forest. -/
theorem small_groups (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R : Type) [Fintype R] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d)))
      (_ : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (_ : k < Fintype.card R)
      (H D : SimpleGraph R)
      (_ : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ((∃ v, δ * d < {w | G.Adj (r, v) (s, w)}.ncard) ∨
        ∃ w, δ * d < {v | G.Adj (s, w) (r, v)}.ncard))
      (_ : ∀ r s, D.Adj r s ↔ r ≠ s ∧ d ≤ (⨅ v, {w | G.Adj (r, v) (s, w)}.ncard) +
        ⨅ w, {v | G.Adj (s, w) (r, v)}.ncard)
      (_ : ∀ c : H.ConnectedComponent, c.supp.ncard ≤ k)
      (_ : (SimpleGraph.fromRel fun c c' : D.ConnectedComponent ↦
        ∃ r s, D.connectedComponentMk r = c ∧ D.connectedComponentMk s = c' ∧
          H.Adj r s).IsAcyclic),
      2 * d ^ Fintype.card R ≤
        {x : R → Fin (2 * d) | ∀ r s, r ≠ s → ¬ G.Adj (r, x r) (s, x s)}.ncard := by
  sorry

end WeakLinks

/-! ## Rows with nested halves -/

namespace NestedHalves

/-- **Nested halves.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. All rows except the at most seven rows in `K` split into two halves, `A r` and its
complement, of `d` labels each, so that for two labels in the same half the neighbours of one in
other rows are among those of the other. Then there are at least `2 * d ^ n` independent
transversals. -/
theorem nested_halves {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (d : ℕ) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (K : Finset R) (few : K.card ≤ 7) (A : ∀ r, Set (L r)) (half : ∀ r ∉ K, (A r).ncard = d)
    (nested : ∀ r ∉ K, ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end NestedHalves

/-! ## Rows of fewer than `2 * d` labels -/

namespace ShortRows

/-- **Short rows.** Every label has at most `d` neighbours in the other rows. If the rows have at
most `2 * d` labels each and at least `2 * d * (n - 1) + k` in all, then there are at least
`k * d ^ (n - 1) / 14000 ^ n` independent transversals. -/
theorem short_rows {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Finite (L r)]
    (d k : ℕ) (size : ∀ r, Nat.card (L r) ≤ 2 * d)
    (total : 2 * d * (Fintype.card R - 1) + k ≤ ∑ r, Nat.card (L r))
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    k * d ^ (Fintype.card R - 1) ≤ 14000 ^ Fintype.card R *
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- If every row has `2 * d` labels, and every label has at most `d` neighbours in the other rows,
then every label lies in at least `(d / 14000) ^ (n - 1)` independent transversals. -/
theorem through_every_label {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Finite (L r)]
    (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (v : Σ r, L r) :
    d ^ (Fintype.card R - 1) ≤ 14000 ^ (Fintype.card R - 1) *
      {x : ∀ r, L r | x v.1 = v.2 ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end ShortRows

/-! ## Two labels in every row -/

namespace TwoChoices

open Finset

/-- The two labels lie in different rows, or the two literals have different variables. -/
def DifferentRows {V : Type*} (e : Sym2 (V × Bool)) : Prop := ¬ (e.map Prod.fst).IsDiag

open scoped Classical in
/-- **Two choices per row.** Every pair `e` of labels in different rows has a conflict `t e` in
`[0, 1]`, and inside every set `S` of rows the conflicts have a sum of at most `#S`. Then the sum
over all choices of the product of `1 - t e` over the pairs `e` in the choice is at least `2`. -/
theorem two_choices {V : Type*} [Fintype V] [Nonempty V] (t : Sym2 (V × Bool) → ℝ)
    (range : ∀ e, DifferentRows e → 0 ≤ t e ∧ t e ≤ 1)
    (sparse : ∀ S : Finset V, ∑ e with DifferentRows e ∧ ∀ l ∈ e, l.1 ∈ S, t e ≤ #S) :
    2 ≤ ∑ x : V → Bool, ∏ e with DifferentRows e ∧ ∀ l ∈ e, x l.1 = l.2, (1 - t e) := by
  sorry

/-- **Two solutions.** A 2-CNF formula is a set `C` of unordered pairs of literals with different
variables. If every set `S` of variables contains at most `#S` clauses, at least two assignments
satisfy the formula. -/
theorem two_solutions {V : Type*} [Fintype V] [Nonempty V] (C : Set (Sym2 (V × Bool)))
    (clauses : ∀ c ∈ C, DifferentRows c)
    (sparse : ∀ S : Finset V, {c ∈ C | ∀ l ∈ c, l.1 ∈ S}.ncard ≤ #S) :
    2 ≤ {x : V → Bool | ∀ c ∈ C, ∃ l ∈ c, x l.1 = l.2}.ncard := by
  sorry

end TwoChoices

/-! ## A prescribed label need not extend `d^(n-1)` ways -/

namespace PinExample

/-- Labels of one row. -/
abbrev Label := Fin 4
/-- Vertices: (row, label). -/
abbrev V := Fin 3 × Label
/-- The directed edge list; `adj` symmetrizes it. -/
def edges (u v : V) : Bool :=
  (u == (0,0) && v.1 != 0 && v.2 == 3) ||
  (u.1 == 1 && v.1 == 2 && u.2 != 3 && v.2 != 3 && u.2 != v.2)
/-- The conflict relation. -/
def adj (u v : V) := edges u v || edges v u
/-- All twelve vertices. -/
def vs : List V := (List.finRange 3).flatMap fun i => (List.finRange 4).map fun j => (i,j)
/-- Number of independent transversals using label `a` in row `0`. -/
def count (a : Label) := ((List.finRange 4).flatMap fun b =>
  (List.finRange 4).filter fun c =>
    !(adj (0,a) (1,b) || adj (0,a) (2,c) || adj (1,b) (2,c))).length

/-- Maximum degree at most two, no edge inside a row, and the label `(0,0)`
extends in only three ways, fewer than `2^(3-1)`. -/
theorem counterexample :
    (∀ i : Fin 3, ∀ j : Fin 4, (vs.filter (adj (i,j))).length ≤ 2) ∧
    (∀ i : Fin 3, ∀ j k : Fin 4, adj (i,j) (i,k) = false) ∧
    (List.finRange 4).map count = [3,10,10,10] ∧ count 0 < 2^(3-1) := by
  sorry

end PinExample
