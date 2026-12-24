module

public import FreeDefinitions
public import RingDefinition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The two inequalities: statements

All theorems that `comparator.json` compares with the proofs. The definitions are in
`Definitions.lean`, `FreeDefinitions.lean` and `RingDefinition.lean`, which need only Mathlib. The numbers are those of the
paper "Two inequalities for counting independent transversals".
-/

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
