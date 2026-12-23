module

public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import ClearSets.AllSizes.All
import ClearSets.FourRows.Graph
import ClearSets.ManyClear.Main
import ClearSets.PairsRings.Rows
import Mathlib.Tactic.Linarith

/-!
# Clear sets of rows: the statements

There is a finite set `I` of rows. The label `v` of the row `i` is the pair `(i, v)` and has the
weight `μ i v`; the weights in each row have the sum 1. Conflicts are the edges of the graph `G`,
between labels of different rows. For each label `p`, also for one of weight 0, the labels in
conflict with `p` have total weight at most `1 / 2`. The theorems on
`meanSets` are stated in a more general form.
All definitions below use Mathlib only.
-/

@[expose] public section

namespace ClearSetsOfRows

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The weight of the labels of the row `k` in conflict with the label `p`. -/
noncomputable def load (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (p : I × V) (k : I) : ℝ :=
  ∑ v, if G.Adj p (k, v) then μ k v else 0

/-- The sum over all rows of the probability that the row is clear, minus `1 / 2`. The rows choose
independently, and a row is clear if its label is in conflict with no other chosen label. -/
noncomputable def excess (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : ℝ :=
  ∑ i, (∑ u, μ i u * ∏ k, (1 - load μ G (i, u) k) - 1 / 2)

/-- The total weight of the conflicts in `G`. The conflict of `(i, u)` and `(k, v)` has the weight
`μ i u * μ k v`. The sum over ordered pairs counts each conflict twice. -/
noncomputable def weight (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : ℝ :=
  1 / 2 * ∑ p : I × V, ∑ q : I × V, if G.Adj p q then μ p.1 p.2 * μ q.1 q.2 else 0

/-- The number of clear rows for the choice `x` of one label `x i` in each row `i`. -/
noncomputable def clearRows (G : SimpleGraph (I × V)) (x : I → V) : ℕ :=
  #{i | ∀ k, ¬ G.Adj (i, x i) (k, x k)}

/-- The mean number of sets of `m` clear rows. Here each row `i` has its own set `V i` of labels,
and conflicts within a row do not count. The inner sum is the probability that all rows in `S` are
clear. -/
noncomputable def meanSets {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (m : ℕ) : ℝ :=
  ∑ S ∈ powersetCard m univ,
    ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i)

/-- **Theorem 1.2, the bound.** If `n ≥ 3000 * m`, the mean number of sets of `m` clear rows is at
least `n.choose m / 2 ^ m`. Only the labels of positive weight have to satisfy the condition. -/
theorem choose_le {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) (hm : 3000 * m ≤ Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ meanSets μ G m :=
  ClearSets.choose_le hm nonneg sum_one half

/-- **Theorem 1.2, equality.** For `m ≥ 2` and `n ≥ 3000 * m` equality holds exactly for the unions
of rings with more than `m` rows each. The row `σ i` follows the row `i` in its ring, so the rings
are the cycles of the permutation `σ`, and the first condition says that each of them has more than
`m` rows. The labels in `A i` and those not in `A i` are the two halves of the row `i`. A label not
in `A i` is in conflict with every label in `A (σ i)`, and there are no other conflicts. Conflicts
within a row and those of labels of weight 0 are arbitrary, because they do not change the mean. -/
theorem choose_eq_iff {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) (hn : 3000 * m ≤ Fintype.card I) :
    meanSets μ G m = ((Fintype.card I).choose m : ℝ) / 2 ^ m ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i k, 0 < k → k ≤ m → (σ ^ k) i ≠ i) ∧
        (∀ i, ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        ∀ i u k v, i ≠ k → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i)) :=
  ClearSets.eq_iff hm hn nonneg sum_one half

/-- **Inequality (2.2).** From sets of `m` clear rows to sets of `m + 1`, for all conflicts. The
mean number of clear rows is `meanSets μ G 1`. -/
theorem succ_le {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (m : ℕ) :
    (meanSets μ G 1 - m) * meanSets μ G m ≤ (m + 1) * meanSets μ G (m + 1) := by
  have h := ClearSets.moment_succ_common (G := G) nonneg sum_one m
  rwa [ClearSets.moment_common nonneg, ClearSets.moment_common nonneg,
    ClearSets.moment_common nonneg] at h

/-- **Theorem 2.1, the first bound.** For `2 * m ≤ n + 2` the mean number of sets of `m` clear rows
is at least the value of the polynomial `X * (X - 1) * ⋯ * (X - m + 1) / m!` at `X = n / 2`. -/
theorem half_choose_le {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) (hm : 2 * m ≤ Fintype.card I + 2) :
    (∏ i ∈ range m, ((Fintype.card I : ℝ) / 2 - i)) / m.factorial ≤ meanSets μ G m := by
  rw [meanSets, ← ClearSets.moment_common nonneg m]
  exact ClearSets.prod_le_moment (ClearSets.system_common nonneg sum_one half) hm

/-- **Theorem 2.1, the second bound.** For `2 * m ≤ n` the mean number of sets of `m` clear rows is
at least `n.choose m / 2 ^ m` times `4 ^ (-m ^ 2 / n)`. -/
theorem choose_mul_le {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) (hm : 2 * m ≤ Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m * (4 : ℝ) ^ (-((m : ℝ) ^ 2 / Fintype.card I)) ≤
      meanSets μ G m := by
  rw [meanSets, ← ClearSets.moment_common nonneg m]
  exact ClearSets.loss_le_moment (ClearSets.system_common nonneg sum_one half) hm

/-- **Theorem 2.1, the bound for all `m`.** The mean number of sets of `m` clear rows is at least
`n.choose m / 2 ^ m` times `640000 ^ (-m ^ 2 / n)`. -/
theorem choose_mul_le_all {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m * (640000 : ℝ) ^ (-((m : ℝ) ^ 2 / Fintype.card I)) ≤
      meanSets μ G m := by
  rw [meanSets, ← ClearSets.moment_common nonneg m]
  exact ClearSets.loss_all (ClearSets.system_common nonneg sum_one half) m

/-- **A step in the proof of Theorem 2.1**, for all `m`. It follows from the bound `(d / 20) ^ n`
for the number of independent transversals in rows of `2 * d` labels. -/
theorem choose_mul_pow_le {V : I → Type*} [∀ i, Fintype (V i)] (μ : ∀ i, V i → ℝ)
    (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2)
    (m : ℕ) : ((Fintype.card I).choose m : ℝ) * (1 / 40) ^ Fintype.card I ≤ meanSets μ G m := by
  rw [meanSets, ← ClearSets.moment_common nonneg m]
  exact ClearSets.Weighted.all_le_moment (ClearSets.system_common nonneg sum_one half) m

/-- **Theorem 1.3, pairs and rings.** Each label `v` is split into `(v, true)` and `(v, false)`,
with the same conflicts. Then conflicts of total weight at most `160 * excess μ G` can be removed,
so that the remaining graph `K` has this form. Some rows are matched in pairs by `pair`. In each
other row the labels with the same second entry are a half of weight `1 / 2`, and `link` matches
some of these halves with halves of other rows, with at most one match between two rows. All
conflicts in `K` are within a pair or between two matched halves. -/
theorem pairs_and_rings (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (nonneg : ∀ i v, 0 ≤ μ i v)
    (sum_one : ∀ i, ∑ v, μ i v = 1) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
    (half : ∀ p, ∑ k, load μ G p k ≤ 1 / 2) :
    ∃ (ν : I → V × Bool → ℝ) (K : SimpleGraph (I × (V × Bool))) (pair : I → Option I)
      (link : I × Bool → Option (I × Bool)),
      (∀ i x, 0 ≤ ν i x) ∧ (∀ i v, ν i (v, true) + ν i (v, false) = μ i v) ∧
      (∀ i u a k v b, K.Adj (i, (u, a)) (k, (v, b)) → G.Adj (i, u) (k, v)) ∧
      (∀ i k, pair i = some k → pair k = some i ∧ k ≠ i) ∧
      (∀ x y, link x = some y → link y = some x ∧ y.1 ≠ x.1 ∧ pair x.1 = none) ∧
      (∀ i k a b a' b', link (i, a) = some (k, b) → link (i, a') = some (k, b') → a = a') ∧
      (∀ i, pair i = none → ∀ b, ∑ v, ν i (v, b) = 1 / 2) ∧
      (∀ i u a k v b, K.Adj (i, (u, a)) (k, (v, b)) →
        pair i = some k ∨ link (i, a) = some (k, b)) ∧
      weight ν (G.comap (fun p : I × (V × Bool) => (p.1, p.2.1)) \ K) ≤ 160 * excess μ G := by
  obtain ⟨ν, K, pair, link, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    ClearSets.PairsRings.exists_pairs_and_rings (μ := μ) (G := G) ⟨nonneg, sum_one, row_ne, half⟩
  refine ⟨ν, K, pair, link, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have h10 : ClearSets.weight ν (G.comap (fun p : I × (V × Bool) => (p.1, p.2.1)) \ K) ≤
    320 * excess μ G := h9
  unfold ClearSets.weight at h10
  unfold weight
  linarith

/-- **Theorem 5.5, four rows.** The mean number of sets of four clear rows is at least
`n.choose 4 / 16`. -/
theorem choose_four_le (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (nonneg : ∀ i v, 0 ≤ μ i v)
    (sum_one : ∀ i, ∑ v, μ i v = 1) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
    (half : ∀ p, ∑ k, load μ G p k ≤ 1 / 2) :
    ((Fintype.card I).choose 4 : ℝ) / 16 ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * ((clearRows G x).choose 4 : ℝ) :=
  ClearSets.choose_four_le μ G ⟨nonneg, sum_one, row_ne, half⟩

end ClearSetsOfRows

#print axioms ClearSetsOfRows.choose_le
#print axioms ClearSetsOfRows.choose_eq_iff
#print axioms ClearSetsOfRows.succ_le
#print axioms ClearSetsOfRows.half_choose_le
#print axioms ClearSetsOfRows.choose_mul_le
#print axioms ClearSetsOfRows.choose_mul_le_all
#print axioms ClearSetsOfRows.choose_mul_pow_le
#print axioms ClearSetsOfRows.pairs_and_rings
#print axioms ClearSetsOfRows.choose_four_le
