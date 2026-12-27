import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The statements of `CheckEmptyRows.lean` without proofs, for Comparator. -/

open Finset
open scoped Classical
namespace EmptyRowsCheck

variable {R : Type*} {L : R → Type*} [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)]

/-- Rows of mass `2`, symmetric costs between `0` and `1`, and loads at most `1`. Costs inside a row
play no role. -/
structure IsSystem (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2
  symm : ∀ v w, κ v w = κ w v
  cost : ∀ v w, 0 ≤ κ v w ∧ κ v w ≤ 1
  load : ∀ v : Σ r, L r, ∑ w with w.1 ≠ v.1, m w * κ v w ≤ 1

/-- The factor of the rows `r` and `s`: `1` if one of them is empty, and `1 - u * κ` otherwise. -/
noncomputable def pair (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (x : ∀ r, Option (L r))
    (r s : R) : ℝ :=
  (x r).elim 1 fun a => (x s).elim 1 fun b => 1 - u * κ ⟨r, a⟩ ⟨s, b⟩

/-- The sum over all choices of at most one label from every row. -/
noncomputable def total (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (m : (Σ r, L r) → ℝ) (z : ℝ) : ℝ :=
  ∑ x : ∀ r, Option (L r), (∏ r, (x r).elim z fun a => m ⟨r, a⟩) *
    ∏ p : R × R with p.1 < p.2, pair κ u x p.1 p.2

/-- **The ring bound with empty rows, for all strengths.** -/
theorem ring_bound [Nonempty R] {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ}
    (h : IsSystem κ m) {u l : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hl : 2 ≤ l) :
    l^(Fintype.card R) + (u/l)^(Fintype.card R) ≤ total κ u m (l + u/l - 2) := by
  sorry

/-- The case `l = 2`: an empty row has the weight `u / 2`. -/
theorem ring_bound_two [Nonempty R] {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ}
    (h : IsSystem κ m) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    2^(Fintype.card R) + (u/2)^(Fintype.card R) ≤ total κ u m (u/2) := by
  sorry

/-- The number of empty rows of a choice. -/
def empty {n k : ℕ} (x : Fin n → Option (Fin k)) : ℕ := #{r | x r = none}

/-- The number of conflicts of a choice, one for each pair of rows with adjacent labels. -/
noncomputable def conflicts {n k : ℕ} (G : SimpleGraph (Fin n × Fin k))
    (x : Fin n → Option (Fin k)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ ∃ a b, x p.1 = some a ∧ x p.2 = some b ∧
    G.Adj (p.1, a) (p.2, b)}

/-- **Graphs.** `n` rows of `2 * d` vertices, and at most `d` neighbours of each vertex in the other
rows. Choose at most one vertex from every row. An empty row has the weight `d * u / 2`, and two
adjacent chosen vertices the weight `1 - u`. -/
theorem graph_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2*d)))
    (hG : ∀ v, #{w | w.1 ≠ v.1 ∧ G.Adj v w} ≤ d) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    d^n * (2^n + (u/2)^n) ≤
      ∑ x : Fin n → Option (Fin (2*d)), (d*u/2)^empty x * (1-u)^conflicts G x := by
  sorry

end EmptyRowsCheck
