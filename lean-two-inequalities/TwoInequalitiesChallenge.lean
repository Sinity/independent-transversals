module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The two inequalities: statements

All theorems that `comparator.json` compares with the proofs. The definitions are
repeated here, so that this file needs only Mathlib. The numbers are those of the
paper "Two inequalities for counting independent transversals".
-/

/-! ## Definitions, the same as in `Definitions.lean` -/

@[expose] public section

section

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- Rows of mass 2; the labels in conflict with one label have mass at most 1. -/
structure IsSystem (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2
  conflicts : ∀ v : Σ r, L r, ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u ≤ 1

/-- Choices in the rows of `A` without conflicts; the rows outside `A` are empty. -/
def IsChoice (G : SimpleGraph (Σ r, L r)) (A : Finset R) (x : ∀ r, Option (L r)) : Prop :=
  (∀ r ∉ A, x r = none) ∧
    ∀ r s, r ≠ s → ∀ a b, x r = some a → x s = some b → ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩

/-- The product of the masses of a choice. -/
noncomputable def weight (m : (Σ r, L r) → ℝ) (z : R → ℝ) (A : Finset R)
    (x : ∀ r, Option (L r)) : ℝ :=
  ∏ r ∈ A, (x r).elim (z r) fun a ↦ m ⟨r, a⟩

/-- `Z(A)`. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) : ℝ :=
  ∑ x with IsChoice G A x, weight m z A x

/-- The mass of the conflicts between the rows `b` and `c`. -/
noncomputable def linkMass (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (b c : R) : ℝ :=
  ∑ a, ∑ a' with b ≠ c ∧ G.Adj ⟨b, a⟩ ⟨c, a'⟩, m ⟨b, a⟩ * m ⟨c, a'⟩

/-- The labels in the rows of `A`. The other rows are left out in `G.comap (rowsOf A)`. -/
def rowsOf (A : Finset R) (v : Σ r : {r // r ∈ A}, L r) : Σ r, L r := ⟨v.1, v.2⟩

/-- The count without free labels. -/
noncomputable def plainCount (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : ℝ :=
  ∑ x : ∀ r, L r with ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩, ∏ r, m ⟨r, x r⟩

/-- The sum of `Z / Z_r` is at least `2`. -/
def FirstInequality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  2 ≤ ∑ r, count G m 0 univ / count G m 0 (univ.erase r)

/-- All `Z_r` are positive, and the sum of `1 / Z_r` is at most `1`. -/
def SecondInequality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  (∀ r, 0 < count G m 0 (univ.erase r)) ∧ ∑ r, 1 / count G m 0 (univ.erase r) ≤ 1

/-- The mass of the labels of row `r` without a conflict with `x`. -/
noncomputable def freeMass (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (x : ∀ r, Option (L r)) (r : R) : ℝ :=
  ∑ a with ∀ s, s ≠ r → ∀ b, x s = some b → ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩, m ⟨r, a⟩

/-- The mean of `freeMass ^ k` over the choices in the other rows. -/
noncomputable def freeMean (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (k : ℕ) (r : R) : ℝ :=
  (∑ x with IsChoice G (univ.erase r) x, weight m z (univ.erase r) x * freeMass G m x r ^ k) /
    count G m z (univ.erase r)

/-- Rows with a conflict between them. -/
def rowGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph R :=
  SimpleGraph.fromRel fun r s ↦ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩

/-- The first inequality for all systems with at least one row. -/
def FirstForAll : Prop :=
  ∀ (n : ℕ) (L : Fin n → Type) [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
    (m : (Σ r, L r) → ℝ), 1 ≤ n → IsSystem G m → FirstInequality G m

/-- The second inequality for all systems. -/
def SecondForAll : Prop :=
  ∀ (n : ℕ) (L : Fin n → Type) [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
    (m : (Σ r, L r) → ℝ), IsSystem G m → SecondInequality G m

/-- The number of neighbours of `v`. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := #{w | G.Adj v w}

/-- The number of independent transversals of `n` rows of `2 * d` vertices. -/
noncomputable def transversalCount (n d : ℕ) (G : SimpleGraph (Fin n × Fin (2 * d))) : ℕ :=
  #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}

end

/-!
# Free labels: further definitions

For a system with free labels of masses `z r > 0` let `Z` be the count, `Z_r` the count without row
`r`, `g_r = Z / Z_r` and `s_r = √(z_r ^ 2 + 4 * z_r)`. The four inequalities below are about one
system and one choice of the masses `z r`. The numbers are those of the paper "Two inequalities for
counting independent transversals".
-/

section

open Finset
open scoped Classical

/-- The larger root `t` of `t + 1 / t = z + 2`. -/
noncomputable def lam (z : ℝ) : ℝ := (z + 2 + √(z ^ 2 + 4 * z)) / 2

/-- `sinh (n * t) / sinh ((n + 1) * t)` for `lam z = exp t`. -/
noncomputable def sinhRatio (n : ℕ) (z : ℝ) : ℝ :=
  (lam z ^ n - (1 / lam z) ^ n) / (lam z ^ (n + 1) - (1 / lam z) ^ (n + 1))

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- The row graph without the edges at row `i`. -/
def withoutRow (G : SimpleGraph (Σ r, L r)) (i : R) : SimpleGraph R :=
  (rowGraph G).deleteEdges ((rowGraph G).incidenceSet i)

/-- Let row `s` be in one part of the rows other than `i`, connected through conflicts. The labels
of row `i` in conflict with a choice in this part have mass at most `1`. -/
def SmallParts (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  ∀ i s, s ≠ i → ∀ x, IsChoice G {r | r ≠ i ∧ (withoutRow G i).Reachable s r} x →
    ∑ a with ∃ r b, x r = some b ∧ G.Adj ⟨i, a⟩ ⟨r, b⟩, m ⟨i, a⟩ ≤ 1

/-- (6.1). In a ring with `n` rows and `z r = z` the mean mass of the blocked labels is
`2 * sinhRatio (n - 1) z`. -/
def RingIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  ∑ r, (2 - freeMean G m z 1 r) ≤ 2 * ∑ r, sinhRatio (Fintype.card R - 1) (z r)

/-- (6.4). The sum of `g_r - s_r ^ 2 / g_r` is at least `0`. -/
def PathIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
    (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r)))

/-- Some row has `g_r ≥ s_r`. -/
def GoodRow (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r)

/-- (6.7). The sum of `(Z ^ 2 - s_r ^ 2 * Z_r ^ 2 - 4) / Z_r` is at least `0`. -/
def SharpIneq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ) : Prop :=
  0 ≤ ∑ r, (count G m z univ ^ 2 - (z r ^ 2 + 4 * z r) * count G m z (univ.erase r) ^ 2 - 4) /
    count G m z (univ.erase r)

/-- The label `v` lies in a block: any two labels of the block in different rows are in conflict,
and no label of the block has other partners. -/
def InBlock (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : Prop :=
  ∃ S : Set (Σ r, L r), v ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x.1 ≠ y.1 → G.Adj x y) ∧
    ∀ x ∈ S, ∀ y, y.1 ≠ x.1 → G.Adj x y → y ∈ S

/-- Every label has all its partners in one row or lies in a block. -/
def OneRowOrBlock (G : SimpleGraph (Σ r, L r)) : Prop :=
  ∀ v, (∀ u w, G.Adj v u → G.Adj v w → u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 = w.1) ∨ InBlock G v

end

/-!
# Rings of rows
-/

section

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [∀ r, Fintype (L r)]

/-- Without the labels of mass `0`, the rows `r 0, …, r (n - 1)` form a ring: every row is divided
into two halves of mass `1`, the second half of every row is in conflict with all of the first half
of the next row, and there are no other conflicts with labels of these rows. -/
def IsRing (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) {n : ℕ} (r : ZMod n → R) : Prop :=
  ∃ first : Set (Σ r, L r), (∀ k, ∑ a with ⟨r k, a⟩ ∈ first, m ⟨r k, a⟩ = 1) ∧
    ∀ k u v, u.1 = r k → v.1 ≠ u.1 → 0 < m u → 0 < m v →
      (G.Adj u v ↔ (u ∉ first ∧ v.1 = r (k + 1) ∧ v ∈ first) ∨
        (u ∈ first ∧ v.1 = r (k - 1) ∧ v ∉ first))

end

end

/-! ## Statements -/

public section

open Finset
open scoped Classical

universe u v

section Theorems

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- Theorem 1.1 (a). -/
theorem two_le_of_both (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (first : FirstInequality G m) (second : SecondInequality G m) : 2 ≤ count G m 0 univ :=
  sorry

/-- Theorem 1.1 (b). The row `r₀` has no conflicts, and the other rows are the given system. -/
theorem le_count_of_free_row (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (r₀ : R) (free : ∀ a, ∀ v : Σ r, L r, v.1 ≠ r₀ → ¬ G.Adj ⟨r₀, a⟩ v)
    (old : ∃ r, r ≠ r₀) (second : SecondInequality G m) :
    1 < count G m 0 (univ.erase r₀) ∧
      2 / (2 - ∑ r ∈ univ.erase r₀, 1 / count G m 0 ((univ.erase r₀).erase r)) ≤
        count G m 0 (univ.erase r₀) :=
  sorry

/-- Theorem 1.1 (b), if all systems satisfy the second inequality. -/
theorem le_count_of_second (second : SecondForAll) {n : ℕ} (hn : 1 ≤ n) (L : Fin n → Type)
    [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m) :
    1 < count G m 0 univ ∧
      2 / (2 - ∑ r, 1 / count G m 0 (univ.erase r)) ≤ count G m 0 univ :=
  sorry

/-- Corollary 1.2, from the second inequality. -/
theorem pow_lt_transversalCount (second : SecondForAll) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d))) (hdeg : ∀ v, degree G v ≤ d) :
    d ^ n < transversalCount n d G :=
  sorry

/-- Corollary 1.2, from both inequalities. -/
theorem two_mul_pow_le_transversalCount (first : FirstForAll) (second : SecondForAll) {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) : 2 * d ^ n ≤ transversalCount n d G :=
  sorry

/-- Theorem 2.1. -/
theorem at_most_four_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R ≤ 4) : SecondInequality G m :=
  sorry

/-- Theorem 2.1, equality for one or two rows. -/
theorem equality_one_or_two_rows [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (two : Fintype.card R ≤ 2) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 :=
  sorry

/-- Theorem 2.1, equality for three rows: the link masses are `1, 1, 1` or `2, 0, 0`. -/
theorem equality_three_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (three : Fintype.card R = 3) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ b c, b ≠ c → linkMass G m b c = 1) ∨ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        linkMass G m a b = 2 ∧ linkMass G m a c = 0 ∧ linkMass G m b c = 0 :=
  sorry

/-- Theorem 2.1, equality for four rows: no label of positive mass has partners of positive mass in
two rows, and the sums of the link masses are `2, 2, 2, 2` or `0, 2, 2, 2`. -/
theorem equality_four_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ u v w, 0 < m u → 0 < m v → 0 < m w → G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 →
        v.1 = w.1) ∧
      ∃ r, (∑ c, linkMass G m r c = 0 ∨ ∑ c, linkMass G m r c = 2) ∧
        ∀ b, b ≠ r → ∑ c, linkMass G m b c = 2 :=
  sorry

/-- Theorem 2.1, the systems with equality for four rows: every link mass is `0`, `1` or `2`, and if
it is `1`, the labels of the two rows with partners in the other row are completely in conflict. So
the rows are a ring of four, two pairs with link mass `2`, or a ring of three and a row without
conflicts. -/
theorem links_for_equality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) (equality : ∑ r, 1 / count G m 0 (univ.erase r) = 1) (b c : R) :
    (linkMass G m b c = 0 ∨ linkMass G m b c = 1 ∨ linkMass G m b c = 2) ∧
      (linkMass G m b c = 1 → ∀ a a', 0 < m ⟨b, a⟩ → 0 < m ⟨c, a'⟩ →
        (∃ y, 0 < m ⟨c, y⟩ ∧ G.Adj ⟨b, a⟩ ⟨c, y⟩) → (∃ x, 0 < m ⟨b, x⟩ ∧ G.Adj ⟨b, x⟩ ⟨c, a'⟩) →
          G.Adj ⟨b, a⟩ ⟨c, a'⟩) :=
  sorry

/-- Theorem 2.2 (a). -/
theorem first_of_forest [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) : FirstInequality G m :=
  sorry

/-- Theorem 2.2 (b). -/
theorem first_of_three_rows [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (three : Fintype.card R ≤ 3) : FirstInequality G m :=
  sorry

/-- Theorem 2.2 (c). Two labels of mass 1 in every row. -/
theorem first_of_two_labels [Nonempty R] (G : SimpleGraph (Σ r, L r))
    (hG : IsSystem G fun _ ↦ 1) (two : ∀ r, Fintype.card (L r) = 2) :
    FirstInequality G fun _ ↦ 1 :=
  sorry

/-- Theorem 3.1. Every row is linked to at most two others. -/
theorem two_partner_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) : SecondInequality G m :=
  sorry

/-- Theorem 4.1. Every label has all its partners in one other row. -/
theorem one_partner_row (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (one : ∀ u v w, G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1) :
    SecondInequality G m ∧
      (Fintype.card R : ℝ) ^ 2 ≤ ∑ r, count G m 0 (univ.erase r) ∧
      (Nonempty R → 2 ≤ count G m 0 univ) :=
  sorry

/-- Theorem 4.4. -/
theorem first_of_one_partner_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m)
    (one : ∀ u v w, G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) : FirstInequality G m :=
  sorry

/-- Theorem 5.1. The bound for the count holds for every set of rows. -/
theorem small_parts (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic)
    (small : ∀ b c, b ≠ c → ∑ a with ∃ a', G.Adj ⟨b, a⟩ ⟨c, a'⟩, m ⟨b, a⟩ ≤ 1) :
    SecondInequality G m ∧ ∀ A : Finset R, (#A : ℝ) + 1 ≤ count G m 0 A :=
  sorry

/-- Lemma 5.2, for every set `A` of rows: the choices that avoid the labels `K` of row `r`. -/
theorem count_avoiding (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) {A : Finset R} {r : R} (hr : r ∈ A) (K : Finset (L r)) :
    2 - ∑ a ∈ K, m ⟨r, a⟩ ≤
      ∑ x with IsChoice G A x ∧ ∀ a ∈ K, x r ≠ some a, weight m 0 A x :=
  sorry

/-- Theorem 5.3. -/
theorem forest_of_five_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (five : Fintype.card R ≤ 5) : SecondInequality G m :=
  sorry

/-- Theorem 6.10, the second inequality, and the count. -/
theorem small_links (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b))) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) :=
  sorry

/-- The simple condition in Theorem 6.10 gives numbers `x` for the condition (6.10). -/
theorem exists_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    ∃ x : R → R → ℝ, (∀ b c, b ≠ c → 0 ≤ x b c) ∧ (∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2) ∧
      ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)) :=
  sorry

/-- Theorem 6.10, the second inequality under the simple condition. -/
theorem small_links_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) :=
  sorry

end Theorems

section Equality

/-- Theorem 2.1, the systems with equality for four rows. Without the labels of mass `0` they are a
ring of four rows, two pairs of rows with link mass `2`, or a ring of three rows and a row without
conflicts. -/
theorem equality_four_rows_systems {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∃ r : ZMod 4 → R, Function.Injective r ∧ IsRing G m r) ∨
      (∃ a b c d, [a, b, c, d].Nodup ∧ linkMass G m a b = 2 ∧ linkMass G m c d = 2) ∨
      ∃ r : ZMod 3 → R, Function.Injective r ∧ IsRing G m r ∧ ∃ d, (∀ k, r k ≠ d) ∧
        ∀ u v, u.1 = d → v.1 ≠ d → 0 < m u → 0 < m v → ¬ G.Adj u v :=
  sorry

end Equality

section SmallLinks

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

theorem small_links_sum (hG : IsSystem G m) (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  sorry

theorem small_links_row [Nonempty R] (hG : IsSystem G m) (x : R → R → ℝ)
    (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c) (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  sorry

theorem small_links_prod (hG : IsSystem G m) (x : R → R → ℝ)
    (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c) (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)))
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  sorry

end SmallLinks

section OneSystem

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem count_eq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) (r : R) :
    count G m z univ / count G m z (univ.erase r) = z r + freeMean G m z 1 r :=
  sorry

theorem star (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (freeMean G m z 2 r - freeMean G m z 1 r - z r * (2 - freeMean G m z 1 r)) /
      (count G m z univ / count G m z (univ.erase r)) :=
  sorry

theorem smallParts_of_forest (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) :
    SmallParts G m :=
  sorry

theorem smallParts_of_mass (hG : IsSystem G m) (small : ∀ i s, s ≠ i →
    ∑ a with ∃ u : Σ r, L r, u.1 ≠ i ∧ (withoutRow G i).Reachable s u.1 ∧ G.Adj ⟨i, a⟩ u,
      m ⟨i, a⟩ ≤ 1) : SmallParts G m :=
  sorry

theorem parts_sum (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  sorry

theorem parts_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  sorry

theorem parts_prod (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  sorry

theorem forest_sum (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  sorry

theorem forest_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  sorry

theorem forest_prod (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  sorry

theorem goodRow_of_pathIneq [Nonempty R] (hG : IsSystem G m) {z : R → ℝ} (hz : ∀ r, 0 < z r)
    (h : PathIneq G m z) : GoodRow G m z :=
  sorry

theorem sum_blocked_le_of_pathIneq (hG : IsSystem G m) {z : R → ℝ} (hz : ∀ r, 0 < z r)
    (h : PathIneq G m z) : ∑ r, (2 - freeMean G m z 1 r) ≤ 2 * ∑ r, 1 / lam (z r) :=
  sorry

/-- **Comparison with the ring.** -/
theorem ring_bound (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      RingIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) :
    ∏ r, (lam (z r) ^ Fintype.card R + (1 / lam (z r)) ^ Fintype.card R) ^
      (1 / Fintype.card R : ℝ) ≤ count G m z univ :=
  sorry

/-- **Comparison with an infinite path.** -/
theorem path_bound (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      GoodRow (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) : ∏ r, lam (z r) ≤ count G m z univ :=
  sorry

/-- **The sharp bound.** -/
theorem sharp_bound [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      SharpIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) :
    ∏ r, lam (z r) + ∏ r, 1 / lam (z r) ≤ count G m z univ :=
  sorry

theorem two_le_of_ringIneq [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      RingIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 2 ≤ plainCount G m :=
  sorry

theorem one_le_of_goodRow (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      GoodRow (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 1 ≤ plainCount G m :=
  sorry

theorem two_le_of_sharpIneq [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      SharpIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 2 ≤ plainCount G m :=
  sorry

end OneSystem

section Graphs

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)] {d : ℕ}

theorem transversals_of_goodRow
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → GoodRow G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  sorry

theorem transversals_of_pathIneq
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → PathIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  sorry

theorem transversals_of_ringIneq [Nonempty R]
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → RingIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  sorry

theorem transversals_of_sharpIneq [Nonempty R]
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → SharpIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  sorry

end Graphs

section TwoLinks

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

theorem two_links_sum (hG : IsSystem G m) (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  sorry

theorem two_links_row [Nonempty R] (hG : IsSystem G m)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  sorry

theorem two_links_prod (hG : IsSystem G m) (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  sorry

end TwoLinks

section Blocks

variable {R : Type u} {L : R → Type v}

theorem oneRowOrBlock_of_partners (G : SimpleGraph (Σ r, L r))
    (h : ∀ v u w, G.Adj v u → G.Adj v w → u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 ≠ w.1 → G.Adj u w) :
    OneRowOrBlock G :=
  sorry

variable [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

theorem blocks_sum (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  sorry

theorem blocks_row [Nonempty R] (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  sorry

theorem blocks_prod (hG : IsSystem G m) (blocks : OneRowOrBlock G) (z : R → ℝ)
    (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  sorry

end Blocks

section Critical

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem plainCount_pos (hG : IsSystem G m) : 0 < plainCount G m :=
  sorry

theorem path_bound_of_critical (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      (∀ r, count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ /
        count (G.comap (rowsOf A)) (m ∘ rowsOf A) z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
      ∏ r, lam (z r) ≤ count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ)
    {z : R → ℝ} (hz : ∀ r, 0 ≤ z r) : ∏ r, lam (z r) ≤ count G m z univ :=
  sorry

theorem one_le_of_critical (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      (∀ r, count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ /
        count (G.comap (rowsOf A)) (m ∘ rowsOf A) z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
      ∏ r, lam (z r) ≤ count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ) :
    1 ≤ plainCount G m :=
  sorry

theorem transversals_of_critical {d : ℕ}
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) →
        (∀ r, count G m z univ / count G m z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
          ∏ r, lam (z r) ≤ count G m z univ)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  sorry

end Critical
