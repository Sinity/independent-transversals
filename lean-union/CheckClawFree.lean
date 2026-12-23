module

public import ClawFree

/-!
# The verified statements, from Mathlib definitions only

`G` is a finite graph on `V`. No vertex of `G` has three neighbours without edges between them. The
vertices are divided into parts, `part v` is the part of `v`, and every edge lies inside a part. For
example, the parts can be the connected components of `G`. In every part `ν` is a probability
distribution.

Choose `n` vertices independently. The `i`-th vertex lies in the part `j` with probability `a i j`,
and then it is chosen with the distribution `ν` in this part. So it is `v` with probability
`a i (part v) * ν v`. The assumption `light` says: for every vertex `v`, the expected number of
chosen vertices that are equal or adjacent to `v` is at most `1`.

* `claw_free`: with probability at least `n! / n ^ n` the `n` vertices are different and no two of
  them are adjacent.
* `claw_free_log_concave`: let `i k` be the sum of `∏ v ∈ S, ν v` over the independent sets `S` of
  size `k`. Then `(k + 2) * i (k + 2) * i k ≤ (k + 1) * i (k + 1) ^ 2`, for all weights `ν ≥ 0`.
-/

@[expose] public section

namespace ClawFreeCheck
open Finset

open scoped Classical in
/-- **Random vertices of a graph with claw-free components.** -/
theorem claw_free {V ι : Type*} [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (clawFree : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
      G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (part : V → ι) (edges : ∀ u v, G.Adj u v → part u = part v)
    (ν : V → ℝ) (ν_nonneg : ∀ v, 0 ≤ ν v) (ν_total : ∀ j, ∑ v with part v = j, ν v = 1)
    (n : ℕ) (a : Fin n → ι → ℝ) (a_nonneg : ∀ i j, 0 ≤ a i j) (a_total : ∀ i, ∑ j, a i j = 1)
    (light : ∀ v, ∑ i, (a i (part v) * ν v + ∑ u with G.Adj v u, a i (part u) * ν u) ≤ 1) :
    (n.factorial : ℝ) / n ^ n ≤
      ∑ f : Fin n → V with ∀ i j, i ≠ j → f i ≠ f j ∧ ¬ G.Adj (f i) (f j),
        ∏ i, (a i (part (f i)) * ν (f i)) := by
  have h := ClawFree.factorial_div_le_of_isClawFree clawFree edges ν_nonneg ν_total a_nonneg
    a_total light
  unfold EqualRows.NoConflict at h
  convert h

open scoped Classical in
/-- **Weighted numbers of independent sets in a claw-free graph.** -/
theorem claw_free_log_concave {V : Type*} [Fintype V] (G : SimpleGraph V)
    (clawFree : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
      G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (ν : V → ℝ) (ν_nonneg : ∀ v, 0 ≤ ν v) (k : ℕ) :
    (k + 2) * ((∑ S : Finset V with G.IsNIndepSet (k + 2) S, ∏ v ∈ S, ν v) *
        ∑ S : Finset V with G.IsNIndepSet k S, ∏ v ∈ S, ν v) ≤
      (k + 1) * (∑ S : Finset V with G.IsNIndepSet (k + 1) S, ∏ v ∈ S, ν v) ^ 2 :=
  ClawFree.indepSum_mul_le clawFree ν_nonneg k

end ClawFreeCheck

#print axioms ClawFreeCheck.claw_free
#print axioms ClawFreeCheck.claw_free_log_concave
