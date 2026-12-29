import Mathlib

/-!
# The statement: flat laws for systems with small local degrees

Theorem 2.1 and Theorem 1.1 A of `paper/pointwise.tex` (Sinity/independent-transversals,
commit 357dc02dc51a1b75b7bd86ea021aa62d52927821), in terms of Mathlib only.

* The rows are `Fin n`, the labels of each row are `Fin (2 * d)`. A label is a pair `(r, a)`.
* The conflicts are the edges of a graph `G` on the labels, never between labels of one row.
* A word is a function `x : Fin n → Fin (2 * d)`. It is legal if it contains no conflict.
* A law on the words is a function `P ≥ 0` with sum one. `P_S(z)` is the sum of `P x` over the
  words `x` that agree with `z` on the rows in `S`.
-/

namespace Pointwise
open Finset
open scoped Classical

/-- A system: no conflict inside a row, at most `d` conflicts at each label, and at most `δ d` of
them with labels of any one row. -/
structure ThinSystem (δ : ℝ) (n d : ℕ) (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop where
  rows : ∀ r a b, ¬ G.Adj (r, a) (r, b)
  degree : ∀ v, G.degree v ≤ d
  localDegree : ∀ v r, (#{a | G.Adj v (r, a)} : ℝ) ≤ δ * d

/-- The marginal `P_S(z)`: the probability that the word agrees with `z` on the rows in `S`. -/
noncomputable def marginal {n k : ℕ} (P : (Fin n → Fin k) → ℝ) (S : Finset (Fin n))
    (z : Fin n → Fin k) : ℝ :=
  ∑ x with ∀ r ∈ S, x r = z r, P x

/-- `P` is a probability law on the words, and every word of positive probability is legal. -/
structure LegalLaw {n k : ℕ} (G : SimpleGraph (Fin n × Fin k)) (P : (Fin n → Fin k) → ℝ) :
    Prop where
  nonneg : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1
  legal : ∀ x, P x ≠ 0 → ∀ r r', ¬ G.Adj (r, x r) (r', x r')

/-- Theorem 1.1 A with the bounds (1) and (3) for one and the same law. The first bound is (1),
`P` is capped. The second one is (3), `P` is flat (Theorem 2.1). -/
def ThinLinks : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ), 1 ≤ d → ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
    ThinSystem δ n d G → ∃ P : (Fin n → Fin (2 * d)) → ℝ, LegalLaw G P ∧
      (∀ S : Finset (Fin n), S.Nonempty → ∀ z, marginal P S z ≤ 1 / (2 * (d : ℝ) ^ #S)) ∧
      ∀ S : Finset (Fin n), S.Nonempty → ∀ z,
        marginal P S z ≤ (2 : ℝ) ^ (((#S : ℝ) - 1) / 2) / (2 * (d : ℝ)) ^ #S

end Pointwise
