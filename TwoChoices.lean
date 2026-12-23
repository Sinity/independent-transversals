module

public import TwoChoices.Main

@[expose] public section

/-!
# Two choices per row

`V` is the finite set of rows, and every row has two labels. A label is a pair `(v, b)` of a row and
a truth value, and a choice of one label from each row is a function `x : V → Bool`. An element of
`Sym2 (V × Bool)` is an unordered pair of labels. In a 2-CNF formula `V` is the set of variables,
and `(v, b)` is the literal "`v` has the value `b`".
-/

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
    2 ≤ ∑ x : V → Bool, ∏ e with DifferentRows e ∧ ∀ l ∈ e, x l.1 = l.2, (1 - t e) :=
  two_le_sum_prod DifferentRows (fun _ h ↦ h) t range sparse

/-- **Two solutions.** A 2-CNF formula is a set `C` of unordered pairs of literals with different
variables. If every set `S` of variables contains at most `#S` clauses, at least two assignments
satisfy the formula. -/
theorem two_solutions {V : Type*} [Fintype V] [Nonempty V] (C : Set (Sym2 (V × Bool)))
    (clauses : ∀ c ∈ C, DifferentRows c)
    (sparse : ∀ S : Finset V, {c ∈ C | ∀ l ∈ c, l.1 ∈ S}.ncard ≤ #S) :
    2 ≤ {x : V → Bool | ∀ c ∈ C, ∃ l ∈ c, x l.1 = l.2}.ncard :=
  two_le_ncard C clauses sparse

end TwoChoices
