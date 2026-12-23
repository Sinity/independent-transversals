module

public import Catalogue
public import Transversals
public import ConstantTen
public import Transversals.Corollaries
public import Transversals.Elimination
public import Transversals.LoadMoment
public import Transversals.Switch
public import DegreeTwo
public import PinExample
public import RingExamples
public import RegularPieces
public import RingLinks
public import DenseLinks
public import OneFreeRow
public import AverageDegree
public import NoOverlap
public import NestedHalves
public import CoreRows
public import MergeDense
public import TwinHalves
public import WeakLinks
public import ShortRows
public import TwoChoices

@[expose] public section

/-!
# Independent transversals at twice the maximum degree

Root of the development and axiom report. The statements are restated, with
their definitions, in `Challenge.lean`.

* `Transversals`: the uniform count `(d/10)^n`, in total and in every
  component under single-row changes; the sharp count under a small local
  degree; independent halves; the coin inequality and binary elimination; the
  conditional moment bounds of the batch argument; simultaneous switches.
* `ConstantTen`: the proof of the uniform count.
* `DegreeTwo`: at maximum degree two, at least `2 ^ (n + 1)` independent transversals for every
  `n ≥ 1`, with equality for `n ≥ 3` exactly for the rings, and at least the factor `1 + 2 ^ (-13)`
  more for every other graph. Finite checks run in the kernel.
* `RingExamples`: the ring for every `d`, rows of other sizes, and further examples.
* `RegularPieces`: the count `2 * d ^ n` if the conflicts lie inside pieces of `2 * d` labels.
* `RingLinks`: the count `2 * d ^ n` if every row is linked to at most two others.
* `DenseLinks`: at least `2 * d ^ n` when dense links join the rows into components that form a
  forest; a density on two related probability spaces.
* `OneFreeRow`: the count `2 * d ^ n` if all rows but one form, after contractions, trees or
  components of at most three rows; two labels in different rows, for at most four rows.
* `AverageDegree`: the asymptotic base under a condition on average degrees, which is best possible.
* `NoOverlap`: the count `2 * d ^ n` if neighbours of a label in different rows are adjacent.
* `NestedHalves`: the count `2 * d ^ n` if all but at most seven rows split into halves with nested
  neighbourhoods.
* `CoreRows`: rows in which at most `d` labels are blocked can be removed one at a time; the count
  `2 * d ^ n` for the components of the rest gives it for the whole graph.
* `MergeDense`: the count `2 * d ^ n` if one row is arbitrary and the others, after merging along
  complete or dense links with some costs, form trees or groups of at most three rows.
* `TwinHalves`: the count `2 * d ^ n` if the rows without a twin half form at most two groups joined
  by dense links.
* `WeakLinks`: a bound for blocks of rows with weak links between them, and the count `2 * d ^ n`
  for small groups of rows with weak links between them.
* `ShortRows`: a count for rows with fewer than `2 * d` labels, and for the independent
  transversals through any one label.
* `TwoChoices`: a weighted count for rows of two labels, and two solutions of a 2-CNF formula, if
  every set of rows or variables contains at most as many conflicts or clauses.
* `PinExample`: three rows and `d = 2`, with one label that lies in only three independent
  transversals, fewer than `d ^ (n - 1)`.
-/

-- Uniform and sharp counts in the catalogue's terms
#print axioms Transversals.uniform_count_ten
#print axioms Transversals.component_count_ten
#print axioms Transversals.uniform_count
#print axioms Transversals.component_count
#print axioms Transversals.full_exists
#print axioms Transversals.sparse_count
#print axioms Transversals.independent_half_count
#print axioms Transversals.Half.with_correction
-- Coins, elimination, batch estimates, switches
#print axioms Transversals.coins
#print axioms Transversals.Elimination.eliminate
#print axioms Transversals.Batch.control
#print axioms Transversals.Batch.avoidance_bound
#print axioms Transversals.Batch.exists_load_rate
#print axioms Transversals.Switch.product_bound
#print axioms Transversals.Switch.product_bound_half
#print axioms Transversals.Switch.exists_product_bound
-- Maximum degree two
#print axioms DegreeTwo.mainBound
#print axioms DegreeTwo.bound
#print axioms DegreeTwo.sharp_iff_ring
#print axioms DegreeTwo.gap
#print axioms DegreeTwo.catalogue
#print axioms DegreeTwo.degreeTwoBound
#print axioms DegreeTwo.listColouring_lower
#print axioms DegreeTwo.listColouring_gt
#print axioms DegreeTwo.larger_rows
#print axioms DegreeTwo.four_classes
#print axioms DegreeTwo.ring_sharp
#print axioms DegreeTwo.Entropy.finiteChecks
#print axioms DegreeTwo.boundAt_small
#print axioms DegreeTwo.sharp_iff_ring_small
#print axioms DegreeTwo.Delete.deletion
#print axioms DegreeTwo.GroupedDeletion.deletion_grouped
#print axioms DegreeTwo.Cert.sound
#print axioms DegreeTwo.one_row_restriction
#print axioms DegreeTwo.link_cases
#print axioms DegreeTwo.donor_two_link
#print axioms DegreeTwo.nine_cycle_cases
#print axioms DegreeTwo.Entropy.chain_subsets
#print axioms DegreeTwo.Entropy.Scheme.bound
#print axioms DegreeTwo.Equality.ring_of_delete
#print axioms DegreeTwo.Equality.not_tight
#print axioms DegreeTwo.catalogue_of_mainBound
-- Conflicts inside pieces of `2 * d` labels
#print axioms RegularPieces.pieces_version
#print axioms RegularPieces.regular_version
#print axioms RegularPieces.table
#print axioms RegularPieces.cut_regular
#print axioms RegularPieces.cut_free
#print axioms RegularPieces.count
#print axioms RegularPieces.one_piece
#print axioms RegularPieces.pairs
#print axioms RegularPieces.assign_le
#print axioms RegularPieces.mapping
#print axioms RegularPieces.E_fall
#print axioms RegularPieces.scalar
#print axioms RegularPieces.row_intact
#print axioms RegularPieces.opp
#print axioms RegularPieces.same
#print axioms RegularPieces.contract
-- Rows linked to at most two others
#print axioms RingLinks.degree_version
#print axioms RingLinks.average_version
#print axioms RingLinks.weighted_version
-- Rows joined by dense links
#print axioms DenseLinks.dense_links
#print axioms DenseLinks.dense_links_two_components
#print axioms DenseLinks.dense_links_of_subgraph
#print axioms DenseLinks.two_rows
#print axioms DenseLinks.MeasuredGraph.GoodUpTo.of_merge
#print axioms DenseLinks.MeasuredGraph.HasLaw.of_merge
-- One free row, average degrees, adjacent neighbours
#print axioms OneFreeRow.one_free_row
#print axioms OneFreeRow.two_labels
#print axioms AverageDegree.average_degree_count
#print axioms AverageDegree.average_degree_sharp
#print axioms NoOverlap.no_overlap
-- Twin halves, weak links
#print axioms TwinHalves.twin_halves
#print axioms TwinHalves.twin_halves_all_but_two
#print axioms DenseLinks.MeasuredGraph.GoodUpTo.of_split
#print axioms WeakLinks.bounded_density
#print axioms WeakLinks.blocks_with_weak_links
#print axioms WeakLinks.small_groups
-- Nested halves, short rows
#print axioms NestedHalves.nested_halves
-- Removing rows
#print axioms CoreRows.bound_of_core
#print axioms CoreRows.blocked_le
-- Merging rows
#print axioms MergeDense.bound_of_merges
#print axioms MergeDense.merge_of_complete
#print axioms MergeDense.merge_of_regular
#print axioms MergeDense.merge_of_le
#print axioms MergeDense.merge_of_cut
#print axioms MergeDense.merge_of_le_three
#print axioms MergeDense.merge_of_dense
#print axioms ShortRows.short_rows
#print axioms ShortRows.through_every_label
-- Two labels in every row
#print axioms TwoChoices.two_choices
#print axioms TwoChoices.two_solutions
-- A prescribed label need not extend
#print axioms PinExample.counterexample
