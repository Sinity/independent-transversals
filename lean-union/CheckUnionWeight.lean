module

public import UnionWeight

/-!
# The verified statement, from Mathlib definitions only

There are `n` rows of labels, `L i` is the set of labels of the row `i`, with weights `w ≥ 0` of sum
`1` in every row. Two labels of different rows are in conflict if they are adjacent in the graph
`G`.

A certificate is a sum of terms of three kinds. In every term the rows are put in a random order
`π`, independent labels are drawn from the rows that a pattern prescribes, and the mean is taken
over the labels and then over all orders `π`.

* A `Pattern` consists of `v` labels in given rows, with prescribed conflicts and prescribed pairs
  without conflict. What it says about two labels in one row has no effect. Its `density` is the
  probability that random labels are as prescribed.
* A `Square` is the mean of `∑ i, ∑ j, φ i * Y i j * φ j`, counted only if the root pattern holds,
  with a positive semidefinite matrix `Y`. Here `φ i` is the conditional probability of the pattern
  `i`, which contains the root and `extra i` more labels, given the labels of the root and the order
  `π`. The root has at most `n - 1` labels. Linear combinations of such probabilities need no
  notation of their own, since they only change the matrix `Y`.
* A `UnionTerm` is a coefficient times the mean of `1 - m(N(x) ∪ N(y))`, counted only if a pattern
  holds in which the labels `x` and `y` are in conflict.
* A `PatternTerm` is a coefficient `≥ 0` times the density of a pattern of at most `n + 1` labels.

`union_weight` says: if `noConflict w G - n! / n ^ n` is the value of the certificate for all
weights and all graphs, then the sum of the coefficients of the union terms, each times the density
of its pattern in `n` disjoint cliques of weight `1 / n` in every row, is `n (h - 1) n! / n ^ n`
with the harmonic number `h = 1 + 1 / 2 + ... + 1 / n`.
-/

@[expose] public section

namespace UnionWeightCheck

open Finset

variable {n v : ℕ}

/-- `v` labels in given rows, with prescribed conflicts and prescribed pairs without conflict.
Only pairs in different rows count. -/
structure Pattern (n v : ℕ) where
  row : Fin v → Fin n
  conflict : Set (Fin v × Fin v)
  free : Set (Fin v × Fin v)

section

variable {L : Fin n → Type} [∀ i, Fintype (L i)]

/-- The labels `x` have the prescribed conflicts and non-conflicts. -/
def Pattern.Holds (P : Pattern n v) (G : SimpleGraph (Σ i, L i)) (x : Fin v → Σ i, L i) : Prop :=
  ∀ a b, (x a).1 ≠ (x b).1 →
    ((a, b) ∈ P.conflict → G.Adj (x a) (x b)) ∧ ((a, b) ∈ P.free → ¬ G.Adj (x a) (x b))

open scoped Classical in
/-- The expectation of `f` for independent labels from the rows `π (row a)`. -/
noncomputable def expect (w : (Σ i, L i) → ℝ) (π : Equiv.Perm (Fin n)) (row : Fin v → Fin n)
    (f : (Fin v → Σ i, L i) → ℝ) : ℝ :=
  ∑ x : Fin v → Σ i, L i with ∀ a, (x a).1 = π (row a), (∏ a, w (x a)) * f x

/-- The mean value over the orders of the rows. -/
noncomputable def meanOrder (f : Equiv.Perm (Fin n) → ℝ) : ℝ := (∑ π, f π) / n.factorial

open scoped Classical in
/-- The probability that random labels from the rows of a pattern have the prescribed conflicts. -/
noncomputable def Pattern.density (P : Pattern n v) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  meanOrder fun π ↦ expect w π P.row fun x ↦ if P.Holds G x then 1 else 0

/-- A quadratic form in the conditional probabilities of patterns that contain the root. -/
structure Square (n : ℕ) where
  size : ℕ
  root : Pattern n size
  size_lt : size < n
  dim : ℕ
  extra : Fin dim → ℕ
  pattern : ∀ i, Pattern n (size + extra i)
  row_eq : ∀ i a, (pattern i).row (Fin.castAdd (extra i) a) = root.row a
  matrix : Fin dim → Fin dim → ℝ
  nonneg : ∀ z : Fin dim → ℝ, 0 ≤ ∑ i, ∑ j, z i * matrix i j * z j

open scoped Classical in
/-- The conditional probability of the pattern `i`, given the labels `x` of the root. -/
noncomputable def Square.prob (S : Square n) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i))
    (π : Equiv.Perm (Fin n)) (x : Fin S.size → Σ i, L i) (i : Fin S.dim) : ℝ :=
  expect w π (fun b ↦ (S.pattern i).row (Fin.natAdd S.size b)) fun y ↦
    if (S.pattern i).Holds G (Fin.append x y) then 1 else 0

open scoped Classical in
/-- The expectation of the quadratic form, if the root pattern holds. -/
noncomputable def Square.value (S : Square n) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)) :
    ℝ :=
  meanOrder fun π ↦ expect w π S.root.row fun x ↦
    if S.root.Holds G x then ∑ i, ∑ j, S.prob w G π x i * S.matrix i j * S.prob w G π x j else 0

/-- A pattern with two labels `x` and `y` in conflict, and a coefficient. -/
structure UnionTerm (n : ℕ) where
  coeff : ℝ
  size : ℕ
  pattern : Pattern n size
  x : Fin size
  y : Fin size
  row_ne : pattern.row x ≠ pattern.row y
  mem : (x, y) ∈ pattern.conflict

open scoped Classical in
/-- The expectation of `1 - m(N(x) ∪ N(y))`, if the pattern holds, times the coefficient. -/
noncomputable def UnionTerm.value (T : UnionTerm n) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  T.coeff * meanOrder fun π ↦ expect w π T.pattern.row fun x ↦
    if T.pattern.Holds G x then
      1 - ∑ z with (z.1 ≠ (x T.x).1 ∧ G.Adj (x T.x) z) ∨ (z.1 ≠ (x T.y).1 ∧ G.Adj (x T.y) z), w z
    else 0

/-- A pattern of at most `n + 1` labels, with a coefficient that is not negative. -/
structure PatternTerm (n : ℕ) where
  coeff : ℝ
  coeff_nonneg : 0 ≤ coeff
  size : ℕ
  size_le : size ≤ n + 1
  pattern : Pattern n size

/-- The three kinds of terms. -/
structure Certificate (n : ℕ) where
  squares : ℕ
  square : Fin squares → Square n
  unions : ℕ
  union : Fin unions → UnionTerm n
  patterns : ℕ
  pattern : Fin patterns → PatternTerm n

/-- The sum of all terms. -/
noncomputable def Certificate.value (C : Certificate n) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ s, (C.square s).value w G + ∑ i, (C.union i).value w G +
    ∑ j, (C.pattern j).coeff * (C.pattern j).pattern.density w G

open scoped Classical in
/-- The probability that independent labels from the rows have no conflict. -/
noncomputable def noConflict (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩

end

/-- `k` disjoint cliques, each with one label in every row. -/
def cliques (n k : ℕ) : SimpleGraph (Σ _ : Fin n, Fin k) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 = v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The weight `1 / k` for every label. -/
noncomputable def uniform (n k : ℕ) : (Σ _ : Fin n, Fin k) → ℝ := fun _ ↦ 1 / k

/-! ### The statement -/

/-- The same pattern for the definitions of the proof, which have the same text. -/
def Pattern.copy (P : Pattern n v) : UnionWeight.Pattern n v := ⟨P.row, P.conflict, P.free⟩

/-- The same certificate for the definitions of the proof. -/
def Certificate.copy (C : Certificate n) : UnionWeight.Certificate n where
  squares := C.squares
  square s :=
    { C.square s with
      root := (C.square s).root.copy
      pattern := fun i ↦ ((C.square s).pattern i).copy }
  unions := C.unions
  union i := { C.union i with pattern := (C.union i).pattern.copy }
  patterns := C.patterns
  pattern j := { C.pattern j with pattern := (C.pattern j).pattern.copy }

/-- **The weight of the union terms in the extreme case is forced.** -/
theorem union_weight (hn : 0 < n) (C : Certificate n)
    (valid : ∀ (L : Fin n → Type) [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
      (G : SimpleGraph (Σ i, L i)), (∀ v, 0 ≤ w v) → (∀ i, ∑ l, w ⟨i, l⟩ = 1) →
        noConflict w G - n.factorial / n ^ n = C.value w G) :
    ∑ i, (C.union i).coeff * (C.union i).pattern.density (uniform n n) (cliques n n) =
      n * (harmonic n - 1) * (n.factorial / n ^ n) :=
  UnionWeight.union_weight hn C.copy valid

end UnionWeightCheck

#print axioms UnionWeightCheck.union_weight
