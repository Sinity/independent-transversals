module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Rows without conflicts: the statements

The rows are the elements of a finite type `I`, and `P i` is a probability distribution on the
labels `V`: the label of row `i`. Labels are in conflict when they are adjacent in the graph `G`.
A choice `x` takes one label from each row, independently. The definitions use Mathlib only.
Labels of weight zero are allowed, and the conditions ignore them. `n` is the number of rows.
-/

namespace RowsWithoutConflicts

open Finset Polynomial Real

section Definitions

variable {I V : Type*}

/-- The number of clear rows: their label has no conflict with the label of another row. -/
def clearRows [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj] (x : I → V) : ℕ :=
  #{i | ∀ j, ¬ G.Adj (x i) (x j)}

/-- The probability of a choice. -/
def prob [Fintype I] (P : I → V → ℝ) (x : I → V) : ℝ := ∏ i, P i (x i)

variable [Fintype V]

/-- The rows are probability distributions on the labels. -/
structure IsRows (P : I → V → ℝ) : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_eq_one : ∀ i, ∑ u, P i u = 1

/-- The mean of a function of the choice. -/
def mean [Fintype I] [DecidableEq I] (P : I → V → ℝ) (f : (I → V) → ℝ) : ℝ := ∑ x, prob P x * f x

/-- The probability that the choice has no conflict. -/
def noConflict [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) : ℝ := ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), prob P x

/-- The weight of the labels of row `j` that are in conflict with the label `u`. -/
def rowLoad (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ) (j : I) (u : V) : ℝ :=
  ∑ v with G.Adj u v, P j v

/-- The load of the label `u` of row `i`: the weight of its conflicts in all other rows. -/
def load [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ)
    (i : I) (u : V) : ℝ := ∑ j ∈ univ.erase i, rowLoad G P j u

/-- Every load is at most `1 / 2`. -/
def LoadLeHalf [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) : Prop := ∀ i u, P i u ≠ 0 → load G P i u ≤ 1 / 2

omit [Fintype V] in
/-- The row `i` is simple: each of its labels has conflicts in at most one other row. Different
labels may have them in different rows. -/
def IsSimple (G : SimpleGraph V) (P : I → V → ℝ) (i : I) : Prop :=
  ∀ j k u v v', i ≠ j → i ≠ k → P i u ≠ 0 → P j v ≠ 0 → P k v' ≠ 0 →
    G.Adj u v → G.Adj u v' → j = k

/-- The probability of a conflict between the rows `i` and `j`. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ) (i j : I) : ℝ :=
  ∑ u, P i u * rowLoad G P j u

/-- The condition on the pairs of rows of Theorem 4.1, with numbers `α i j`. -/
structure PairCondition [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) (α : I → I → ℝ) : Prop where
  nonneg : ∀ i j, i ≠ j → 0 ≤ α i j
  sum_le : ∀ i, ∑ j ∈ univ.erase i, α i j ≤ 1
  le_mul : ∀ i j, i ≠ j → link G P i j ≤ α i j * α j i
  two_mul_le : ∀ i j, i ≠ j → 2 * link G P i j ≤ min (α i j) (α j i)

/-- Two rows are adjacent if some label of the one is in conflict with some label of the other. -/
def rowGraph (G : SimpleGraph V) (P : I → V → ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ u v, P i u ≠ 0 ∧ P j v ≠ 0 ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨h, u, v, hu, hv, huv⟩ ↦ ⟨h.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The number `h` of conflicts in a choice, one for each pair of rows. -/
noncomputable def conflicts (G : SimpleGraph V) (x : I → V) : ℕ := (G.comap x).edgeSet.ncard

/-- The probability of exactly `m` conflicts. -/
noncomputable def conflictProb [Fintype I] [DecidableEq I] (G : SimpleGraph V) (P : I → V → ℝ)
    (m : ℕ) : ℝ := ∑ x : I → V with conflicts G x = m, prob P x

/-- The polynomial `F t`, the mean of `t ^ h`. -/
noncomputable def genPoly [Fintype I] [DecidableEq I] (G : SimpleGraph V) (P : I → V → ℝ) :
    ℝ[X] := ∑ x : I → V, C (prob P x) * X ^ conflicts G x

/-- The inequality (D), in the variable `t = tanh x ^ 2`; see `ineqD_iff`. -/
def IneqD (n : ℕ) (F : ℝ[X]) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → 4 * t * (1 - t) * F.derivative.derivative.eval t +
    (2 * (1 - t) + 4 * (n - 1) * t) * F.derivative.eval t - n * (n - 1) * F.eval t ≤ 0

/-- The ring with `n` rows. The label `(i, true)` stands for the half `A i` of row `i` and
`(i, false)` for the half `B i`, and `B i` is in conflict with `A (i + 1)`. -/
def ringGraph (n : ℕ) : SimpleGraph (ZMod n × Bool) :=
  SimpleGraph.fromRel fun u v ↦ u.2 = false ∧ v = (u.1 + 1, true)

open scoped Classical in
/-- The sum of `(1 + z) ^ k` over all choices of one half from each row, where `k` is the number of
clear rows. -/
noncomputable def halvesPoly {n : ℕ} [NeZero n] (G : SimpleGraph (ZMod n × Bool)) : ℝ[X] :=
  ∑ h : ZMod n → Bool, (1 + X) ^ clearRows G fun i ↦ (i, h i)

/-- **A system near the ring.** The half `A i` of row `i` has the weight `1 / 2`, and the other
labels form the half `B i`. Each label of `B i` has conflicts with labels of `A (i + 1)` of weight
at least `(1 - ε) / 2`, and each label of `A (i + 1)` with labels of `B i` of this weight. There is
no condition on other conflicts. -/
structure IsNearRing [DecidableEq V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod n → V → ℝ) (A : ZMod n → Finset V) (ε : ℝ) : Prop where
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  right : ∀ i u, P i u ≠ 0 → u ∉ A i →
    (1 - ε) / 2 ≤ ∑ v ∈ A (i + 1) with G.Adj u v, P (i + 1) v
  left : ∀ i v, P (i + 1) v ≠ 0 → v ∈ A (i + 1) →
    (1 - ε) / 2 ≤ ∑ u ∈ (A i)ᶜ with G.Adj u v, P i u

/-- The label `u` of row `i` and the label `v` of row `k` are in the halves `B j` and `A (j + 1)`
for some `j`, where `B j` consists of the labels of row `j` that are not in `A j`. In the ring
these are the pairs in conflict. -/
def IsRingPair [DecidableEq V] {n : ℕ} (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) : Prop :=
  (k = i + 1 ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = k + 1 ∧ v ∉ A k ∧ u ∈ A i)

instance [DecidableEq V] {n : ℕ} (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) :
    Decidable (IsRingPair A i k u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- **A system with few added conflicts.** The half `A i` of row `i` has the weight `1 / 2`. For
each label the conflicts that are not in the ring have weight at most `1 / 1000`. Any number of
conflicts of the ring may be missing. -/
structure HasFewAdded [DecidableEq V] {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod n → V → ℝ) (A : ZMod n → Finset V) : Prop where
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  added : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v with G.Adj u v ∧ ¬ IsRingPair A i k u v, P k v ≤ 1 / 1000

/-- Four times the weight of the pairs of labels in `B i` and `A (i + 1)` that are not in conflict.
It is `1` if there are no conflicts between these halves. -/
def missing [DecidableEq V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod n → V → ℝ)
    (A : ZMod n → Finset V) (i : ZMod n) : ℝ :=
  4 * ∑ u ∈ (A i)ᶜ, ∑ v ∈ A (i + 1) with ¬ G.Adj u v, P i u * P (i + 1) v

end Definitions

variable {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Simple rows (Theorem 3.1) -/

/-- **The coefficients.** If all rows are simple and `m < n`, then the mean number of sets of `m`
clear rows is at least `n.choose m / 2 ^ m`. -/
theorem choose_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-- **The probability of no conflict** is at least `2 / 2 ^ n`, if all rows are simple. -/
theorem two_div_le [Nonempty I] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) : 2 / 2 ^ Fintype.card I ≤ noConflict G P := sorry

/-- **All coefficients together:** if all rows are simple and `k` is the number of clear rows, then
the mean of `(1 + z) ^ k` is at least `(1 + z / 2) ^ n + (z / 2) ^ n` in every coefficient. -/
theorem coeff_le [Nonempty I] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) (m : ℕ) :
    ((1 + C (1 / 2) * X : ℝ[X]) ^ Fintype.card I + (C (1 / 2) * X) ^ Fintype.card I).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := sorry

/-! ### A condition on the pairs of rows (Theorem 4.1) -/

/-- **All coefficients together,** under the condition on the pairs of rows. The loads need not be
at most `1 / 2`. -/
theorem coeff_le_of_pairCondition [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    {α : I → I → ℝ} (h : PairCondition G P α) (m : ℕ) :
    ((1 + C (1 / 2) * X : ℝ[X]) ^ Fintype.card I + (C (1 / 2) * X) ^ Fintype.card I).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := sorry

/-- **The coefficients,** under the condition on the pairs of rows. -/
theorem choose_le_of_pairCondition {P : I → V → ℝ} (rows : IsRows P) {α : I → I → ℝ}
    (h : PairCondition G P α) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-- The condition holds if, for every row `i`, the sum of `max √p (2 * p)` over the probabilities
`p` of a conflict with the other rows is at most `1`. -/
theorem pairCondition_of_sqrt {P : I → V → ℝ} (rows : IsRows P)
    (h : ∀ i, ∑ j ∈ univ.erase i, max √(link G P i j) (2 * link G P i j) ≤ 1) :
    PairCondition G P fun i j ↦ max √(link G P i j) (2 * link G P i j) := sorry

/-! ### An average load of at most one quarter (Theorem 4.2) -/

/-- **The coefficients.** For every row let the probabilities of a conflict with the other rows have
the sum at most `1 / 4`. Then the mean number of sets of `m` clear rows is at least
`(1 + m / n) * n.choose m / 2 ^ m`, for every `m`. -/
theorem choose_le_of_average_load [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (average : ∀ i, ∑ j ∈ univ.erase i, link G P i j ≤ 1 / 4) (m : ℕ) :
    (1 + m / Fintype.card I) * ((Fintype.card I).choose m / 2 ^ m : ℝ) ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-- **All coefficients together:** the mean of `(1 + z) ^ k`, where `k` is the number of clear rows,
is at least `(1 + z) * (1 + z / 2) ^ (n - 1)` in every coefficient. -/
theorem coeff_le_of_average_load [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (average : ∀ i, ∑ j ∈ univ.erase i, link G P i j ≤ 1 / 4) (m : ℕ) :
    ((1 + X) * (1 + C (1 / 2) * X) ^ (Fintype.card I - 1) : ℝ[X]).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := sorry

/-! ### Two and three rows, small components, and unions (Theorems 5.1 to 5.3, Section 1) -/

/-- **Two rows.** The mean number of sets of two clear rows is at least `n.choose 2 / 4`. -/
theorem choose_two_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) :
    ((Fintype.card I).choose 2 : ℝ) / 2 ^ 2 ≤ mean P fun x ↦ ((clearRows G x).choose 2 : ℝ) := sorry

/-- **Three rows.** The mean number of sets of three clear rows is at least `n.choose 3 / 8`, if
there are at least four rows. -/
theorem choose_three_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (four : 4 ≤ Fintype.card I) :
    ((Fintype.card I).choose 3 : ℝ) / 2 ^ 3 ≤ mean P fun x ↦ ((clearRows G x).choose 3 : ℝ) := sorry

/-- **Small components.** If every connected component of the graph of rows has at most five rows,
then the mean number of sets of `m` clear rows is at least `n.choose m / 2 ^ m`, for every `m`. -/
theorem choose_le_of_components {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-- **Unions.** The bound for all `m` passes from two systems to their union, if there are no
conflicts between them. -/
theorem choose_le_union {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (apart : ∀ i j u v, P (.inl i) u ≠ 0 → P (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (left : ∀ m, ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤
      mean (fun i ↦ P (.inl i)) fun x ↦ ((clearRows G x).choose m : ℝ))
    (right : ∀ m, ((Fintype.card J).choose m : ℝ) / 2 ^ m ≤
      mean (fun j ↦ P (.inr j)) fun x ↦ ((clearRows G x).choose m : ℝ)) (m : ℕ) :
    ((Fintype.card (I ⊕ J)).choose m : ℝ) / 2 ^ m ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-! ### One arbitrary row (Theorem A.1 and Lemma A.2) -/

/-- **The bound for each label.** The row `o` is arbitrary, the other rows are simple, and `n ≥ 4`.
Then row `o` has the label `u` and there is no conflict with probability at least
`P o u * (2 - 2 * load G P o u) / 2 ^ (n - 1)`. For `P o u ≠ 0` this is a bound for the probability
of no conflict, given that row `o` has the label `u`. -/
theorem label_le [DecidableEq V] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o : I}
    (simple : ∀ i, i ≠ o → IsSimple G P i) (four : 4 ≤ Fintype.card I) (u : V) :
    P o u * ((2 - 2 * load G P o u) / 2 ^ (Fintype.card I - 1)) ≤
      ∑ x : I → V with x o = u ∧ ∀ i j, ¬ G.Adj (x i) (x j), prob P x := sorry

/-- **One arbitrary row.** If all rows but one are simple, then the probability of no conflict is at
least `2 / 2 ^ n`. -/
theorem two_div_le_of_one_arbitrary {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    {o : I} (simple : ∀ i, i ≠ o → IsSimple G P i) : 2 / 2 ^ Fintype.card I ≤ noConflict G P :=
  sorry

/-- **Blocked labels.** Let all rows be simple and `n ≥ 3`. The labels `B i` of row `i` are blocked,
and `s` is the sum of their probabilities over all rows. Then the probability of no conflict and no
blocked label is at least `max 0 (2 - 2 * s) / 2 ^ n`. -/
theorem field_le [DecidableEq V] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) (three : 3 ≤ Fintype.card I) (B : I → Finset V) :
    max 0 (2 - 2 * ∑ i, ∑ u ∈ B i, P i u) / 2 ^ Fintype.card I ≤
      ∑ x : I → V with (∀ i, x i ∉ B i) ∧ ∀ i j, ¬ G.Adj (x i) (x j), prob P x := sorry

/-! ### Two arbitrary rows (Theorems B.1 and B.2) -/

/-- **Two arbitrary rows without heavy pairs.** The rows `o` and `o'` are arbitrary and the others
are simple. For two rows `i` and `j` other than `o` and `o'`, the labels of row `i` that have
conflicts with row `j` have probability at most `1 / 2` together, or the same holds for `j` and `i`.
Then the probability of no conflict is at least `2 / 2 ^ n`. -/
theorem two_div_le_of_light {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i)
    (light : ∀ i j, i ≠ o → i ≠ o' → j ≠ o → j ≠ o' → i ≠ j →
      ∑ u with ∃ v, P j v ≠ 0 ∧ G.Adj u v, P i u ≤ 1 / 2 ∨
        ∑ u with ∃ v, P i v ≠ 0 ∧ G.Adj u v, P j u ≤ 1 / 2) :
    2 / 2 ^ Fintype.card I ≤ noConflict G P := sorry

/-- **Two arbitrary rows that are often in conflict.** The rows `o` and `o'` are arbitrary, the
others are simple, and `n ≥ 5`. Then the probability of no conflict is at least
`4 * link G P o o' * (2 / 2 ^ n)`. -/
theorem link_mul_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i) (five : 5 ≤ Fintype.card I) :
    4 * link G P o o' * (2 / 2 ^ Fintype.card I) ≤ noConflict G P := sorry

/-- The bound `2 / 2 ^ n`, if a conflict between the two arbitrary rows has probability at least
`1 / 4`. -/
theorem two_div_le_of_quarter {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i) (five : 5 ≤ Fintype.card I)
    (quarter : 1 / 4 ≤ link G P o o') : 2 / 2 ^ Fintype.card I ≤ noConflict G P := sorry

/-! ### Any number of arbitrary rows (Theorems B.3 and B.4) -/

/-- **Any number of arbitrary rows.** The rows `I` are simple, the rows `J` are arbitrary, and there
are no conflicts inside these two groups. If each arbitrary row has conflicts with at most two of
the `N ≥ 1` simple rows, then the probability of no conflict is at least `2 / 4 ^ N`. -/
theorem two_div_le_of_groups [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j'))
    (two : ∀ j, {i | (rowGraph G P).Adj (.inl i) (.inr j)}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P := sorry

/-- **At most three simple rows.** The rows `I` are simple, the rows `J` are arbitrary, and there
are no conflicts inside these two groups. If there are `N` simple rows with `1 ≤ N ≤ 3`, then the
probability of no conflict is at least `2 / 4 ^ N`, for any number of arbitrary rows. -/
theorem two_div_le_of_three_simple [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j')) (three : Fintype.card I ≤ 3) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P := sorry

/-- **Theorem B.4.** Theorem B.3 holds also if one arbitrary row `o` has conflicts with any number
of simple rows. -/
theorem two_div_le_of_groups_except_one [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j')) (o : J)
    (two : ∀ j ≠ o, {i | (rowGraph G P).Adj (.inl i) (.inr j)}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P := sorry

/-! ### Near the ring (Theorems 11.1 to 11.3) -/

/-- **One conflict in the ring.** Let `x` and `y` be labels of different rows of the ring. When the
conflict of `x` and `y` is added, the loss in every coefficient is at most `3 / 4` of the gain when
any one conflict of the ring is removed. If `x` and `y` are in conflict already, the loss is
zero. -/
theorem loss_le_gain {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x y : ZMod n × Bool} (hxy : x.1 ≠ y.1)
    (i : ZMod n) (m : ℕ) :
    (halvesPoly (ringGraph n) - halvesPoly (ringGraph n ⊔ SimpleGraph.edge x y)).coeff m ≤
      3 / 4 * (halvesPoly ((ringGraph n).deleteEdges {s((i, false), (i + 1, true))}) -
        halvesPoly (ringGraph n)).coeff m := sorry

/-- **All coefficients together,** for a system near the ring: the mean of `(1 + z) ^ k`, where `k`
is the number of clear rows, is at least `(1 + z / 2) ^ n + (z / 2) ^ n` in every coefficient. -/
theorem coeff_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    (m : ℕ) : ((1 + C (1 / 2) * X : ℝ[X]) ^ n + (C (1 / 2) * X) ^ n).coeff m ≤
      (∑ x : ZMod n → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := sorry

/-- **The coefficients,** for a system near the ring and `m < n`. -/
theorem choose_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    {m : ℕ} (hm : m < n) :
    (n.choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := sorry

/-- **The probability of no conflict** is at least `2 / 2 ^ n` for a system near the ring. -/
theorem two_div_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) :
    2 / 2 ^ n ≤ noConflict G P := sorry

/-- **Equality only for the ring.** If the bound for a system near the ring is attained in one
coefficient `m` with `1 ≤ m ≤ n`, then the conflicts between labels of positive weight are exactly
those of the ring. -/
theorem adj_iff_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n)
    (heq : (∑ x : ZMod n → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m =
      ((1 + C (1 / 2) * X : ℝ[X]) ^ n + (C (1 / 2) * X) ^ n).coeff m)
    {i j : ZMod n} (hij : i ≠ j) {u v : V} (hu : P i u ≠ 0) (hv : P j v ≠ 0) :
    G.Adj u v ↔ (j = i + 1 ∧ u ∉ A i ∧ v ∈ A j) ∨ (i = j + 1 ∧ v ∉ A j ∧ u ∈ A i) := sorry

/-- **Theorem 11.3.** With few added conflicts, there is no conflict with probability at least
`2 / 2 ^ n`. The distance `1 / 1000` from the ring does not depend on `n`. -/
theorem two_div_le_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) : 2 / 2 ^ n ≤ noConflict G P := sorry

/-- **Theorem 11.3**, the stronger bound. Each `i` contributes the measure of the missing conflicts
between `B i` and `A (i + 1)`, but at most `1 / 500`. -/
theorem add_div_le_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) :
    (2 + (∑ i, min (1 / 500) (missing G P A i)) / 3) / 2 ^ n ≤ noConflict G P := sorry

/-- **Theorem 11.3**, the case of equality: the conflicts between labels of positive weight are
those of the ring. -/
theorem adj_iff_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) (heq : noConflict G P = 2 / 2 ^ n) {i k : ZMod n} (hik : i ≠ k)
    {u v : V} (hu : P i u ≠ 0) (hv : P k v ≠ 0) : G.Adj u v ↔ IsRingPair A i k u v := sorry

/-! ### The inequality (D) (Theorems 12.1 and 12.2) -/

/-- The second form of (D): `K'' ≤ n ^ 2 * K` for `K x = cosh x ^ n * F (tanh x ^ 2)`. -/
theorem ineqD_iff (n : ℕ) (F : ℝ[X]) : IneqD n F ↔ ∀ x, 0 < x →
    deriv (deriv fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) x ≤
      n ^ 2 * (cosh x ^ n * F.eval (tanh x ^ 2)) := sorry

/-- **(D) implies the bound** `2 / 2 ^ n` for the probability of no conflict. -/
theorem two_div_le_of_ineqD [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (h : IneqD (Fintype.card I) (genPoly G P)) : 2 / 2 ^ Fintype.card I ≤ noConflict G P := sorry

omit [DecidableRel G.Adj] in
/-- **Unions.** If (D) holds for the rows `I` and for the rows `J`, and there are no conflicts
between these parts, then (D) holds for all rows together. -/
theorem ineqD_union {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (apart : ∀ i j u v, P (.inl i) u ≠ 0 → P (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (left : IneqD (Fintype.card I) (genPoly G fun i ↦ P (.inl i)))
    (right : IneqD (Fintype.card J) (genPoly G fun j ↦ P (.inr j))) :
    IneqD (Fintype.card (I ⊕ J)) (genPoly G P) := sorry

/-- **The variance.** If every load is exactly `1 / 2`, then the variance of the number of conflicts
is at least `n / 16`. -/
theorem le_variance {P : I → V → ℝ} (rows : IsRows P)
    (half : ∀ i u, P i u ≠ 0 → load G P i u = 1 / 2) : (Fintype.card I : ℝ) / 16 ≤
      mean P (fun x ↦ (conflicts G x : ℝ) ^ 2) - mean P (fun x ↦ (conflicts G x : ℝ)) ^ 2 := sorry

/-- **(D) for small components:** it holds if every connected component of the graph of rows has at
most five rows. -/
theorem ineqD_of_components {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) :
    IneqD (Fintype.card I) (genPoly G P) := sorry

/-- The bound `2 / 2 ^ n`, if every connected component has at most five rows. -/
theorem two_div_le_of_components [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) :
    2 / 2 ^ Fintype.card I ≤ noConflict G P := sorry

/-! ### Counterexamples to (D) (Theorem 12.3)

The manuscript constructs these counterexamples as trees of rows; the formal statements below assert
only the existence of systems with the stated row counts and conflict probabilities. -/

/-- **Counterexamples to (D).** For every `k` there is a system with `n = (106 * 4 ^ k + 5) / 3`
rows (constructed as a tree in the manuscript) in which exactly one conflict is at least
`9 * 2 ^ 2 ^ k` times as likely as no conflict. -/
theorem exists_trees (k : ℕ) : ∃ (I V : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : I → V → ℝ),
      3 * Fintype.card I = 106 * 4 ^ k + 5 ∧ IsRows P ∧ LoadLeHalf G P ∧
      0 < conflictProb G P 0 ∧ 9 * 2 ^ 2 ^ k * conflictProb G P 0 ≤ conflictProb G P 1 := sorry

/-- **(D) is false** for a system with `36183` rows (constructed as a tree in the manuscript). -/
theorem not_ineqD : ∃ (I V : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : I → V → ℝ), Fintype.card I = 36183 ∧
      IsRows P ∧ LoadLeHalf G P ∧ ¬ IneqD (Fintype.card I) (genPoly G P) := sorry

/-- **No polynomial** `p n` can replace `n ^ 2` in (D): it fails for all large `k`
(on the tree systems of the manuscript). -/
theorem no_polynomial (p : ℝ[X]) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ (I V : Type) (_ : Fintype I)
    (_ : DecidableEq I) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
    (P : I → V → ℝ), 3 * Fintype.card I = 106 * 4 ^ k + 5 ∧ IsRows P ∧ LoadLeHalf G P ∧
      ¬ ∀ x, 0 < x → deriv (deriv fun x ↦
          cosh x ^ Fintype.card I * (genPoly G P).eval (tanh x ^ 2)) x ≤
        p.eval (Fintype.card I : ℝ) *
          (cosh x ^ Fintype.card I * (genPoly G P).eval (tanh x ^ 2)) := sorry

end RowsWithoutConflicts
