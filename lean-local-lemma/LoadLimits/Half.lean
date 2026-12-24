module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Rows of `2 * n + 1` labels, every label with `n + 1` conflicts, and no choice without conflict

This is the construction of Szabó and Tardos, with `m = n + 1`. There are two sides, and each side
has the rows `some i`, `i < n`, and `none`. Every label has a *kind*: on each side there are the
kinds `inl i` for `i < n` and `inr k` for `k ≤ n`.

* The row `some i` has `n + 1` labels of the kind `inl i` and `n` of the kind `inr (i + 1)`.
* The row `none` has `n + 1` labels of the kind `inr 0` and one of each kind `inr (i + 1)`.

So there are `n + 1` labels of every kind. The kinds `inl i` and `inr i` of one side are opposite,
and so are the kinds `inr n` of the two sides. Labels of opposite kinds are in conflict.

If a choice without conflict has no label of the kind `inr n` on some side, then the row
`some (n - 1)` has a label of the kind `inl (n - 1)`. So no row has the kind `inr (n - 1)`, and so
on, down to `inr 0`. This excludes all labels of the row `none`. Hence both sides have a label of the
kind `inr n`, and these two are in conflict.
-/

namespace LoadLimits.Half

open Finset

variable {n : ℕ}

/-- The rows. -/
abbrev Row (n : ℕ) := Bool × Option (Fin n)

/-- The labels of a row. -/
abbrev Label (n : ℕ) := Fin (n + 1) ⊕ Fin n

/-- The kinds of labels on one side. -/
abbrev Kind (n : ℕ) := Fin n ⊕ Fin (n + 1)

/-- The kind of a label of a row. -/
def kind : Option (Fin n) → Label n → Kind n
  | some i, .inl _ => .inl i
  | some i, .inr _ => .inr i.succ
  | none, .inl _ => .inr 0
  | none, .inr i => .inr i.succ

/-- Opposite kinds: the side, and the kind on this side. -/
def Opposite : Bool × Kind n → Bool × Kind n → Prop
  | (s, .inl i), (t, .inr k) => s = t ∧ k = i.castSucc
  | (s, .inr k), (t, .inl i) => s = t ∧ k = i.castSucc
  | (s, .inr k), (t, .inr l) => s ≠ t ∧ k = Fin.last n ∧ l = Fin.last n
  | (_, .inl _), (_, .inl _) => False

/-- Labels of opposite kinds are in conflict. -/
def graph (n : ℕ) : SimpleGraph (Row n × Label n) where
  Adj v w := Opposite (v.1.1, kind v.1.2 v.2) (w.1.1, kind w.1.2 w.2)
  symm := ⟨by
    rintro ⟨⟨s, i⟩, a⟩ ⟨⟨t, j⟩, b⟩ h
    generalize kind i a = k at *
    generalize kind j b = l at *
    rcases k with k | k <;> rcases l with l | l <;> simp_all [Opposite, eq_comm]⟩
  loopless := ⟨by
    rintro ⟨⟨s, i⟩, a⟩ h
    generalize kind i a = k at *
    rcases k with k | k <;> simp_all [Opposite]⟩

/-- Labels of one row are not in conflict. -/
theorem not_adj_row (r : Row n) (a b : Label n) : ¬ (graph n).Adj (r, a) (r, b) := by
  obtain ⟨s, _ | i⟩ := r <;> rcases a with a | a <;> rcases b with b | b <;>
    simp [graph, Opposite, kind, Fin.ext_iff]

/-- There are `n + 1` labels of every kind. -/
theorem card_kind (k : Kind n) :
    ∑ i : Option (Fin n), ∑ a : Label n, (if kind i a = k then 1 else 0) = n + 1 := by
  rcases k with k | k
  · simp [Fintype.sum_option, kind]
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [Fintype.sum_option, kind, Fin.succ_ne_zero]
    · simp [Fintype.sum_option, kind, (Fin.succ_ne_zero k).symm, add_comm]

/-- Every kind has exactly one opposite. -/
theorem exists_opposite (p : Bool × Kind n) : ∃ q, ∀ q', Opposite p q' ↔ q' = q := by
  obtain ⟨s, i | k⟩ := p
  · refine ⟨(s, .inr i.castSucc), ?_⟩
    rintro ⟨t, j | l⟩ <;> simp [Opposite, eq_comm]
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · refine ⟨(!s, .inr (Fin.last n)), ?_⟩
      rintro ⟨t, j | l⟩
      · simp [Opposite, (Fin.castSucc_lt_last j).ne']
      · cases s <;> cases t <;> simp [Opposite]
    · refine ⟨(s, .inl i), ?_⟩
      rintro ⟨t, j | l⟩
      · simp [Opposite, eq_comm]
      · simp [Opposite, (Fin.castSucc_lt_last i).ne]

open scoped Classical in
/-- Every label has `n + 1` conflicts. -/
theorem card_conflicts (r : Row n) (a : Label n) :
    ∑ q, #{b | (graph n).Adj (r, a) (q, b)} = n + 1 := by
  obtain ⟨⟨t, k⟩, hq⟩ := exists_opposite (r.1, kind r.2 a)
  have h : ∀ q b, (graph n).Adj (r, a) (q, b) ↔ q.1 = t ∧ kind q.2 b = k := fun q b =>
    (hq _).trans Prod.ext_iff
  simp only [h, card_filter, Fintype.sum_prod_type, ite_and]
  rw [Fintype.sum_eq_single t fun s hs => by simp [hs]]
  simpa using card_kind k

/-- On each side some row has a label of the last kind `inr n`. -/
theorem exists_last {x : Row n → Label n}
    (hx : ∀ r q, ¬ (graph n).Adj (r, x r) (q, x q)) (s : Bool) :
    ∃ i, kind i (x (s, i)) = .inr (Fin.last n) := by
  by_contra! hlast
  have key : ∀ k : Fin (n + 1), ∀ i, kind i (x (s, i)) ≠ .inr k := by
    intro k
    induction k using Fin.reverseInduction with
    | last => exact hlast
    | cast k ih =>
      have hk : kind (some k) (x (s, some k)) = .inl k := by
        have := ih (some k)
        cases h : x (s, some k) <;> simp_all [kind]
      intro i hi
      exact hx (s, some k) (s, i) (by simp [graph, hk, hi, Opposite])
  cases h : x (s, none) with
  | inl a => exact key 0 none (by rw [h]; rfl)
  | inr i => exact key i.succ none (by rw [h]; rfl)

/-- Every choice has a conflict. -/
theorem exists_adj (x : Row n → Label n) : ∃ r q, (graph n).Adj (r, x r) (q, x q) := by
  by_contra! hx
  obtain ⟨i, hi⟩ := exists_last hx false
  obtain ⟨j, hj⟩ := exists_last hx true
  exact hx (false, i) (true, j) (by simp [graph, hi, hj, Opposite])

end LoadLimits.Half
