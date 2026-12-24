module

public import FreeDefinitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The two inequalities: statements

All theorems that `comparator.json` compares with the proofs. The definitions are in
`Definitions.lean` and `FreeDefinitions.lean`, which import only Mathlib. The numbers are those of the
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

/-- Theorem 6.10, the second inequality, and the count. -/
theorem small_links (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b))) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) :=
  sorry

/-- Theorem 6.10, the simple condition. -/
theorem small_links_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) :=
  sorry

end Theorems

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
