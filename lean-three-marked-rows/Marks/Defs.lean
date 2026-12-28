import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certificates

Systems of `n` rows, the count `F`, and the terms of a certificate, as in Section 1 of
"Eight rows need three marked rows".
-/

open Finset

namespace Marks

/-- A system with `n` rows. The labels of row `i` are the pairs `(i, v)`. Weights may be zero. -/
structure Sys (n : ℕ) (V : Type) [Fintype V] where
  p : Fin n → V → ℝ
  pos : ∀ i v, 0 ≤ p i v
  sum : ∀ i, ∑ v, p i v = 1
  edge : Fin n × V → Fin n × V → Prop
  symm : ∀ {x y}, edge x y → edge y x
  cross : ∀ {x y}, edge x y → x.1 ≠ y.1

section
variable {n : ℕ} {V : Type} [Fintype V] (S : Sys n V)
open scoped Classical

/-- The probability of the labels in conflict with `x`. -/
noncomputable def Sys.load (x : Fin n × V) : ℝ :=
  ∑ i, ∑ v, if S.edge x (i, v) then S.p i v else 0

/-- `2ⁿ` times the probability that independent labels from the rows have no conflict. -/
noncomputable def Sys.F : ℝ :=
  2 ^ n * ∑ v : Fin n → V, (∏ i, S.p i (v i)) *
    if ∀ i j, ¬ S.edge (i, v i) (j, v j) then 1 else 0

/-- A term: `k` positions in rows, a set of pairs of positions, and `t` marked positions.
A position may be marked several times. -/
structure Term (n : ℕ) where
  k : ℕ
  row : Fin k → Fin n
  pattern : Finset (Fin k × Fin k)
  t : ℕ
  mark : Fin t → Fin k

/-- Number of positions and factors. -/
def Term.cost (T : Term n) : ℕ := T.k + T.t

/-- The rows with a marked position. -/
def Term.marked (T : Term n) : Finset (Fin n) := univ.image fun l ↦ T.row (T.mark l)

/-- The mean of a term when its rows are placed by `σ`. The pairs of positions `i < j` in conflict must
be exactly the pairs of the pattern. -/
noncomputable def Sys.valAt (T : Term n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ v : Fin T.k → V, (∏ i, S.p (σ (T.row i)) (v i)) *
    (if ∀ i j, i < j → (S.edge (σ (T.row i), v i) (σ (T.row j), v j) ↔ (i, j) ∈ T.pattern)
      then 1 else 0) *
    ∏ l, (1 - 2 * S.load (σ (T.row (T.mark l)), v (T.mark l)))

/-- The mean of a term for a random order of the rows. -/
noncomputable def Sys.val (T : Term n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), S.valAt T σ) / n.factorial

end

/-- Every row has two labels of probability `1 / 2`, every label is in conflict with at most one other
label. -/
structure Sys.HalfMatching {n : ℕ} (S : Sys n Bool) : Prop where
  half : ∀ i v, S.p i v = 1 / 2
  matching : ∀ x y z, S.edge x y → S.edge x z → y = z

/-- A certificate for `F ≥ c` on the half-row matchings with `n` rows, of cost at most `n`. -/
structure Certificate (n : ℕ) (c : ℝ) where
  ι : Type
  [fin : Fintype ι]
  a : ι → ℝ
  pos : ∀ i, 0 ≤ a i
  term : ι → Term n
  cost : ∀ i, (term i).cost ≤ n
  eq : ∀ S : Sys n Bool, S.HalfMatching → S.F - c = ∑ i, a i * S.val (term i)

end Marks
