module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The statements of `DegreeTwo/Consequences.lean`, `CoreRows.lean` and `RingExamples.lean` without
proofs, for Comparator.
-/

@[expose] public section


/-!
# Independent transversals

The rows form a finite type `R`, row `r` has the labels `L r`, and `G` is a graph on
all labels. Edges inside a row play no role.
-/

namespace RingExamples

variable {R : Type*} {L : R → Type*}

/-- No two labels chosen in different rows are adjacent. -/
def Independent (G : SimpleGraph (Σ r, L r)) (x : ∀ r, L r) : Prop :=
  ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩

/-- The number of independent transversals. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) : ℕ := {x | Independent G x}.ncard

/-- The number of neighbours of `v` in the other rows. -/
noncomputable def crossDegree (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : ℕ :=
  {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard

end RingExamples

/-!
# The ring

The rows are numbered modulo `n`. Row `i` has the labels `(true, a)`, which face row
`i + 1`, and `(false, a)`, which face row `i - 1`, for `a < d`. Facing halves are joined
completely. For `n ≥ 3` the ring has maximum degree `d` and exactly `2 * d ^ n`
independent transversals: all labels point forwards, or all point backwards. So the
conjectured bound `2 * d ^ n` cannot be improved, for any `d`.

The ring is Example 17 of Cames van Batenburg, Haxell, Kang and Wdowinski (arXiv:2611.21966).
-/

namespace RingExamples

open Finset

/-- A label of the ring: a direction and a number below `d`. -/
abbrev Label (d : ℕ) := Bool × Fin d

/-- The ring on `n` rows of `2 * d` labels. -/
def ring (n d : ℕ) : SimpleGraph (Σ _ : ZMod n, Label d) where
  Adj u v := u ≠ v ∧ ((v.1 = u.1 + 1 ∧ u.2.1 = true ∧ v.2.1 = false) ∨
    (u.1 = v.1 + 1 ∧ v.2.1 = true ∧ u.2.1 = false))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n d : ℕ}

/-- Every label of the ring has exactly `d` neighbours. -/
theorem ring_degree (hn : 2 ≤ n) (v : Σ _ : ZMod n, Label d) :
    crossDegree (ring n d) v = d := by
  sorry

/-- The independent transversals that point in the direction `b`. -/
def pointing (n d : ℕ) (b : Bool) : Set (ZMod n → Label d) := {x | ∀ i, (x i).1 = b}

/-- **The ring has exactly `2 * d ^ n` independent transversals.** -/
theorem ring_count (hn : 2 ≤ n) : count (ring n d) = 2 * d ^ n := by
  sorry

/-- Every label of the ring lies in exactly `d ^ (n - 1)` independent transversals. -/
theorem ring_count_through (hn : 2 ≤ n) (i : ZMod n) (l : Label d) :
    {x | Independent (ring n d) x ∧ x i = l}.ncard = d ^ (n - 1) := by
  sorry

/-! ### The reconfiguration graph -/

/-- Two independent transversals are neighbours if they differ in one row. -/
def reconfiguration {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r)) :
    SimpleGraph {x : ∀ r, L r // Independent G x} where
  Adj x y := ∃! r, x.1 r ≠ y.1 r
  symm := ⟨fun _ _ ⟨r, h, hu⟩ => ⟨r, h.symm, fun s hs => hu s (Ne.symm hs)⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

/-- Two independent transversals of the ring are connected by single changes iff they point
the same way. So the reconfiguration graph has two components, of `d ^ n` members each. -/
theorem ring_reachable (hn : 2 ≤ n) (x y : {x // Independent (ring n d) x}) :
    (reconfiguration (ring n d)).Reachable x y ↔ (x.1 0).1 = (y.1 0).1 := by
  sorry

end RingExamples

/-!
# Larger rows, and rows made of blocks

`larger_rows` and `four_classes` use the bound `2 ^ (n + 1)` for rows of four
labels and maximum degree two, which is a hypothesis here.
-/

namespace RingExamples

open Finset

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

variable {K : R → Type*} [∀ r, Fintype (K r)]

/-- The graph of blocks: two blocks are adjacent if some of their labels are. -/
def blocks (G : SimpleGraph (Σ r, L r)) (π : ∀ r, L r → K r) : SimpleGraph (Σ r, K r) where
  Adj u v := u ≠ v ∧ ∃ a b, π u.1 a = u.2 ∧ π v.1 b = v.2 ∧ G.Adj ⟨u.1, a⟩ ⟨v.1, b⟩
  symm := ⟨fun _ _ ⟨h, a, b, h1, h2, h3⟩ => ⟨h.symm, b, a, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Rows of four labels -/

/-- The sharp bound for maximum degree two: at least `2 ^ (n + 1)` independent transversals
in every graph with `n ≥ 1` rows of four labels. -/
def DegreeTwoBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Σ _ : Fin n, Fin 4),
    (∀ v, crossDegree G v ≤ 2) → 2 ^ (n + 1) ≤ count G

/-- Rows of any sizes `|L r| ≥ 4`: at least `2 ^ (n + 1) * ∏ (|L r| / 4)`. -/
theorem larger_rows (H : DegreeTwoBound) [Nonempty R] (G : SimpleGraph (Σ r, L r))
    (hL : ∀ r, 4 ≤ Fintype.card (L r)) (hd : ∀ v, crossDegree G v ≤ 2) :
    2 ^ (Fintype.card R + 1) * ∏ r, Fintype.card (L r) ≤ 4 ^ Fintype.card R * count G := by
  sorry

/-- Rows of `4 * m` labels in four classes of `m`, each class joined to at most two classes
of other rows: with `d = 2 * m` there are at least `2 * d ^ n` independent transversals. -/
theorem four_classes (H : DegreeTwoBound) [Nonempty R] (G : SimpleGraph (Σ r, L r)) {m : ℕ}
    (π : ∀ r, L r → Fin 4) (hm : ∀ r k, {a | π r a = k}.ncard = m)
    (hd : ∀ v, crossDegree (blocks G π) v ≤ 2) :
    2 * (2 * m) ^ Fintype.card R ≤ count G := by
  sorry

end RingExamples

/-!
# A ring with one edge removed

Removing any edge from the ring adds exactly `(n - 1) * d ^ (n - 2)` independent
transversals. A new one contains both ends of the edge, in rows `i` and `i + 1`. Read the
rows from `i + 1` round to `i`: they point backwards up to some place and forwards after
it, which leaves `n - 1` places, and the numbers in the other `n - 2` rows are free.
-/

namespace RingExamples

open Finset

variable {n d : ℕ}

/-- The ring without the edge from `(true, a)` in row `i` to `(false, b)` in row `i + 1`. -/
def cutRing (n d : ℕ) (i : ZMod n) (a b : Fin d) : SimpleGraph (Σ _ : ZMod n, Label d) :=
  (ring n d).deleteEdges {s(⟨i, true, a⟩, ⟨i + 1, false, b⟩)}

/-- **Removing one edge from the ring adds `(n - 1) * d ^ (n - 2)` independent transversals.** -/
theorem cutRing_count (hn : 2 ≤ n) (i : ZMod n) (a b : Fin d) :
    count (cutRing n d i a b) = 2 * d ^ n + (n - 1) * d ^ (n - 2) := by
  sorry

end RingExamples

/-!
# Three small graphs of maximum degree two

Graphs with `3`, `4` and `5` rows of four labels that have `18`, `40` and `80`
independent transversals. The ring has `16`, `32` and `64`. The edges `(r, a, s, b)`
join label `a` of row `r` to label `b` of row `s`; a computer search found them.
-/

namespace RingExamples

/-- The graph with the listed edges. -/
def ofEdges (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) : SimpleGraph (Σ _ : Fin n, Fin 4) where
  Adj u v := u ≠ v ∧ ((u.1.val, u.2.val, v.1.val, v.2.val) ∈ E ∨
    (v.1.val, v.2.val, u.1.val, u.2.val) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) : DecidableRel (ofEdges n E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def edges₃ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,1), (0,1,1,3), (0,3,1,1), (0,3,1,3), (0,0,2,1), (0,1,2,3), (0,2,2,1), (0,2,2,3),
    (1,0,2,0), (1,0,2,2), (1,2,2,0), (1,2,2,2)]

def edges₄ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,2), (0,0,2,1), (0,1,2,1), (0,1,2,3), (0,2,3,0), (0,2,3,1), (0,3,3,0), (0,3,3,1),
    (1,0,2,0), (1,0,2,2), (1,1,2,0), (1,1,2,2), (1,2,3,2), (1,3,3,2), (1,3,3,3), (2,3,3,3)]

def edges₅ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,2), (0,0,1,3), (0,1,1,2), (0,1,1,3), (0,2,2,2), (0,2,2,3), (0,3,4,0), (0,3,4,1),
    (1,1,2,2), (1,1,2,3), (1,0,4,0), (1,0,4,1), (2,0,3,2), (2,0,3,3), (2,1,3,2), (2,1,3,3),
    (3,0,4,2), (3,0,4,3), (3,1,4,2), (3,1,4,3)]

theorem example₃ : (∀ v, crossDegree (ofEdges 3 edges₃) v ≤ 2) ∧
    count (ofEdges 3 edges₃) = 18 := by
  sorry

theorem example₄ : (∀ v, crossDegree (ofEdges 4 edges₄) v ≤ 2) ∧
    count (ofEdges 4 edges₄) = 40 := by
  sorry

theorem example₅ : (∀ v, crossDegree (ofEdges 5 edges₅) v ≤ 2) ∧
    count (ofEdges 5 edges₅) = 80 := by
  sorry

end RingExamples

/-!
# Two consequences of the bound for maximum degree two

The rows are the elements of `R`, the row `r` has the labels `L r`, and `G` is a graph on all
labels. Edges inside a row play no role. `RingExamples.count G` is the number of independent
transversals, and `RingExamples.crossDegree G v` the number of neighbours of `v` in other rows.

* `larger_rows`: rows of at least four labels, and at most two neighbours for every label;
* `four_classes`: rows made of four classes, each with edges to at most two classes in other rows.
-/

namespace DegreeTwo

open Finset

variable {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- **Larger rows.** If the row `r` has `|L r| ≥ 4` labels and every label has at most two
neighbours in other rows, there are at least `2 ^ (n + 1) * ∏ r, |L r| / 4` independent
transversals. -/
theorem larger_rows (G : SimpleGraph (Σ r, L r)) (size : ∀ r, 4 ≤ Fintype.card (L r))
    (degree : ∀ v, RingExamples.crossDegree G v ≤ 2) :
    (2 : ℚ) ^ (Fintype.card R + 1) * ∏ r, (Fintype.card (L r) / 4 : ℚ) ≤ RingExamples.count G := by
  sorry

/-- **Four classes.** If every row is split by `c` into four classes of `d / 2` labels and every
class has edges to at most two classes in other rows, there are at least `2 * d ^ n` independent
transversals. -/
theorem four_classes (G : SimpleGraph (Σ r, L r)) {d : ℕ} (even : Even d) (c : ∀ r, L r → Fin 4)
    (size : ∀ r k, {a | c r a = k}.ncard = d / 2)
    (degree : ∀ r k, {q : Σ _ : R, Fin 4 | q.1 ≠ r ∧
      ∃ a b, c r a = k ∧ c q.1 b = q.2 ∧ G.Adj ⟨r, a⟩ ⟨q.1, b⟩}.ncard ≤ 2) :
    2 * d ^ Fintype.card R ≤ RingExamples.count G := by
  sorry

end DegreeTwo

/-!
# Removing rows one at a time

`R` is the finite set of rows, `L r` the set of labels of the row `r`, and `G` a graph on all
labels. Every row has at least `2 * d` labels. An independent transversal is a choice `x` of one
label from each row with no edge between two chosen labels. Edges inside a row play no role. Two
rows are linked if there is an edge between them.

* `bound_of_core`: rows are removed one at a time, each of them such that every choice of labels
  from the rows still there blocks at most `d` of its labels. The set `S` of rows left over is not
  empty. If every component `C` of the graph on `S` has at least `2 * d ^ |C|` independent
  transversals, then `G` has at least `2 * d ^ n`, where `n` is the number of all rows.
* `blocked_le`: at most `d` labels of a row are blocked if the largest numbers of its labels
  adjacent to one label of another row add up to at most `d`.
-/

namespace CoreRows

/-- **Removing rows.** The bound for the components of the rows left over gives the bound for the
whole graph. -/
theorem bound_of_core {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, 2 * d ≤ Nat.card (L r)) (G : SimpleGraph (Σ r, L r))
    (S : Set R) (nonempty : S.Nonempty)
    (removals : Relation.ReflTransGen (fun A B : Set R ↦ ∃ l ∈ A, B = A \ {l} ∧
      ∀ x : ∀ r, L r, {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d) Set.univ S)
    (H : SimpleGraph S) (linked : ∀ r s, H.Adj r s ↔ r ≠ s ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩)
    (components : ∀ C : H.ConnectedComponent, 2 * d ^ C.supp.ncard ≤
      {x : ∀ r : C.supp, L r.1 | ∀ r s, r ≠ s → ¬ G.Adj ⟨r.1, x r⟩ ⟨s.1, x s⟩}.ncard) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Few blocked labels.** A condition under which a row may be removed. -/
theorem blocked_le {R : Type*} {L : R → Type*} [∀ r, Finite (L r)] (d : ℕ)
    (G : SimpleGraph (Σ r, L r)) (l : R) (B : Finset R)
    (sum : ∑ r ∈ B, ⨆ b : L r, {a : L l | G.Adj ⟨l, a⟩ ⟨r, b⟩}.ncard ≤ d) (x : ∀ r, L r) :
    {a : L l | ∃ r ∈ B, G.Adj ⟨l, a⟩ ⟨r, x r⟩}.ncard ≤ d := by
  sorry

end CoreRows
