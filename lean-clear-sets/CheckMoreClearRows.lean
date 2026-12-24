module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Basic.Real.Basic
import MoreClearRows.Chebyshev
import MoreClearRows.MeanEquality
import MoreClearRows.Signs
import MoreClearRows.ThreeEquality

/-!
# Clear rows: four further statements

There is a finite set `I` of rows. The label `v` of the row `i` is the pair `⟨i, v⟩` and has the
weight `μ i v`; the weights in each row have the sum `1`. Conflicts are the edges of the graph `G`.
Each row takes one label at random, independently, and a row is clear if its label is in conflict
with no label chosen in another row. All definitions below use Mathlib only.
-/

@[expose] public section

namespace MoreClearRowsCheck

open Finset
open scoped Classical

/-! ### Section 4: a bound for weighted matching polynomials -/

/-- Every pair in `M` has two points, and no point is in two pairs. -/
def IsMatching {I : Type*} (M : Finset (Sym2 I)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ i ∈ e, i ∈ f → e = f

/-- The weighted matching polynomial of the set `s`, at `x`. -/
noncomputable def matchingPolynomial {I : Type*} (b : Sym2 I → ℝ) (s : Finset I) (x : ℝ) : ℝ :=
  ∑ M ∈ s.sym2.powerset with IsMatching M, (-1) ^ #M * x ^ (#s - 2 * #M) * ∏ e ∈ M, b e ^ 2

private lemma matchingPolynomial_eq {I : Type*} (b : Sym2 I → ℝ) (s : Finset I) (x : ℝ) :
    matchingPolynomial b s x = MoreClearRows.matchingSum x (fun e ↦ -b e ^ 2) s :=
  sum_congr rfl fun M _ ↦ by rw [prod_neg, mul_assoc, mul_left_comm]

/-- **The bound by the Chebyshev polynomial.** The weights `b s(i, j)` are in `[0, 1 / 2]`, and have
sum at most `1` for each `i`. -/
theorem chebyshev_le {I : Type*} {b : Sym2 I → ℝ} {s : Finset I} (hs : s.Nonempty)
    (nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ b s(i, j))
    (le_half : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b s(i, j) ≤ 1 / 2)
    (sum_le : ∀ i ∈ s, ∑ j ∈ s.erase i, b s(i, j) ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    (Polynomial.Chebyshev.T ℝ #s).eval x / 2 ^ (#s - 1) ≤ matchingPolynomial b s x := by
  rw [matchingPolynomial_eq]
  exact MoreClearRows.chebyshev_le hs nonneg le_half sum_le hx

/-- **Equality for the cycle** `0, 1, …, n - 1` with the weight `1 / 2` on each pair of neighbours,
for all `x`. -/
theorem chebyshev_eq {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    matchingPolynomial (fun e ↦ if ∃ i < n, e = s(i, (i + 1) % n) then 1 / 2 else 0) (range n) x =
      (Polynomial.Chebyshev.T ℝ n).eval x / 2 ^ (n - 1) := by
  rw [matchingPolynomial_eq]
  exact MoreClearRows.chebyshev_eq x hn

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)]

/-! ### Corollary 6.1 -/

/-- **Corollary 6.1.** All loads are at most `1 / 2`. The mean number of clear rows, the sum over
all rows of the probability that the row is clear, is half the number of rows exactly for the unions
of rings and full pairs. The permutation `σ` has no fixed point. The rows `i` with `σ (σ i) = i` are
in pairs `i`, `σ i`, and all loads there are `1 / 2`, from the partner. The other rows are in rings,
and `σ i` follows `i`: the labels in `A i` and those not in `A i` are the two halves of the row
`i`, and a label not in `A i` is in conflict with every label in `A (σ i)`. There are no other
conflicts, except within a row and for labels of weight `0`. -/
theorem mean_eq_iff (μ : ∀ i, V i → ℝ) (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v)
    (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    ∑ i, ∑ x : ∀ i, V i with ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i) =
        (Fintype.card I : ℝ) / 2 ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i, σ i ≠ i) ∧
        (∀ i, σ (σ i) ≠ i → ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        (∀ i u k v, i ≠ k → σ (σ i) ≠ i → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i))) ∧
        ∀ i u, σ (σ i) = i → 0 < μ i u →
          ∑ v, (if G.Adj ⟨i, u⟩ ⟨σ i, v⟩ then μ (σ i) v else 0) = 1 / 2 := by
  rw [← ClearSets.mean_eq_iff nonneg sum_one half, powersetCard_one, sum_map]
  simp

/-! ### Theorem 5.4 -/

/-- **Theorem 5.4, equality**, for at least seven rows. All loads are at most `1 / 2`. The mean
number of sets of three clear rows is `n.choose 3 / 8` exactly for the unions of rings with at least four
rows each: `σ i` follows `i`, the labels in `A i` and those not in `A i` are the two halves of the
row `i`, and a label not in `A i` is in conflict with every label in `A (σ i)`. There are no other
conflicts, except within a row and for labels of weight `0`. -/
theorem three_eq_iff (rows : 7 ≤ Fintype.card I) (μ : ∀ i, V i → ℝ) (G : SimpleGraph (Σ i, V i))
    (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (half : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    ∑ S ∈ powersetCard 3 univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i) =
          ((Fintype.card I).choose 3 : ℝ) / 2 ^ 3 ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i k, 0 < k → k ≤ 3 → (σ ^ k) i ≠ i) ∧
        (∀ i, ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        ∀ i u k v, i ≠ k → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i)) :=
  ClearSets.three_eq_iff rows nonneg sum_one half

/-! ### Proposition 7.3 -/

/-- **Proposition 7.3.** Every label has conflicts in at most one other row. For any two rows `i`
and `k`, the labels of `i` with conflicts in `k` have weight at most `1 / 2`, or `i` and `k` have no
conflicts with other rows and the loads in `i` are at most `1 / 2`. Let `s i` be `1` if the row `i`
is clear and `-1` if not. Then the mean of the `m`-th elementary symmetric function of the numbers
`s i` is nonnegative for every `m`. Labels of weight `0` do not count. -/
theorem signs_nonneg (μ : ∀ i, V i → ℝ) (G : SimpleGraph (Σ i, V i)) (nonneg : ∀ i v, 0 ≤ μ i v)
    (sum_one : ∀ i, ∑ v, μ i v = 1)
    (one : ∀ i u k v l v', i ≠ k → i ≠ l → 0 < μ i u → 0 < μ k v → 0 < μ l v' →
      G.Adj ⟨i, u⟩ ⟨k, v⟩ → G.Adj ⟨i, u⟩ ⟨l, v'⟩ → k = l)
    (half : ∀ i k, i ≠ k → (∑ u with ∃ v, 0 < μ k v ∧ G.Adj ⟨i, u⟩ ⟨k, v⟩, μ i u ≤ 1 / 2) ∨
      ((∀ u, 0 < μ i u → ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) ∧
        ∀ l, l ≠ i → l ≠ k → ∀ w, 0 < μ l w → (∀ u, 0 < μ i u → ¬ G.Adj ⟨i, u⟩ ⟨l, w⟩) ∧
          ∀ v, 0 < μ k v → ¬ G.Adj ⟨k, v⟩ ⟨l, w⟩)) (m : ℕ) :
    0 ≤ ∑ x : ∀ i, V i, (∏ i, μ i (x i)) * ∑ S ∈ powersetCard m univ, ∏ i ∈ S,
      if ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩ then (1 : ℝ) else -1 :=
  MoreClearRows.signs_nonneg nonneg sum_one one half m

end MoreClearRowsCheck

#print axioms MoreClearRowsCheck.chebyshev_le
#print axioms MoreClearRowsCheck.chebyshev_eq
#print axioms MoreClearRowsCheck.mean_eq_iff
#print axioms MoreClearRowsCheck.three_eq_iff
#print axioms MoreClearRowsCheck.signs_nonneg
