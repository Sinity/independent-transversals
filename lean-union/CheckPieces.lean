module

public import Gurvits
public import Pieces

@[expose] public section

/-!
# Van der Waerden's bound for permanents and for labels in pieces

Statements from Mathlib definitions only.
-/

namespace PiecesCheck
open Finset

section Permanents
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permanent of a doubly stochastic matrix of order `n` is at least `n! / n ^ n`. -/
theorem factorial_div_pow_le_permanent {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤ A.permanent :=
  Gurvits.factorial_div_pow_le_permanent hA

/-- For a nonnegative matrix `A` and a doubly stochastic matrix `p` of order `n`, the permanent of
`A` is at least `n! / n ^ n` times the product of all `(A i j / p i j) ^ p i j`. A factor with
`p i j = 0` is `1`. -/
theorem factorial_div_pow_mul_prod_le_permanent {A p : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hp : p ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
      ∏ i, ∏ j, (A i j / p i j) ^ p i j ≤ A.permanent :=
  Gurvits.factorial_div_pow_mul_prod_le_permanent hA hp

end Permanents

section Pieces
variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- Let `p` be a nonnegative matrix with row sums `1` and column sums at most `1`, and let
`a ≥ 0`. The sum of `∏ i, a i (f i)` over all injective `f` is at least `n! / n ^ n` times the
product of all `(a i j / p i j) ^ p i j`. -/
theorem factorial_div_pow_mul_prod_le_sum_injective {κ : Type*} [Fintype κ] {a p : ι → κ → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1)
    (col : ∀ j, ∑ i, p i j ≤ 1) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
      ∏ i, ∏ j, (a i j / p i j) ^ p i j ≤
        ∑ f : ι → κ with Function.Injective f, ∏ i, a i (f i) :=
  Pieces.factorial_div_pow_mul_prod_le_sum_injective ha hp row col

section Labels
variable {κ : Type*} [Fintype κ] {Λ : ι → Type*} [∀ i, Fintype (Λ i)]
  {C : ∀ i j, Λ i → Λ j → Prop}

open scoped Classical in
/-- The labels in each of `n` rows have weights of sum `1`, every piece has weight at most `1`, and
labels in conflict belong to the same piece. The choices of one label from each row without conflict
have weight at least `n! / n ^ n`. -/
theorem factorial_div_pow_le_sum_no_conflict {m : ∀ i, Λ i → ℝ} (hm : ∀ i x, 0 ≤ m i x)
    (row : ∀ i, ∑ x, m i x = 1) (piece : ∀ i, Λ i → κ)
    (light : ∀ j, ∑ i, ∑ x with piece i x = j, m i x ≤ 1)
    (hC : ∀ i j x y, i ≠ j → C i j x y → piece i x = piece j y) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤
      ∑ f : ∀ i, Λ i with ∀ i j, i ≠ j → ¬ C i j (f i) (f j), ∏ i, m i (f i) :=
  Pieces.factorial_div_pow_le_sum_no_conflict hm row piece light hC

open scoped Classical in
/-- Rows of `r` labels and pieces of at most `r` labels: there are at least `r ^ n * n! / n ^ n`
choices of one label from each row without conflict. -/
theorem pow_mul_factorial_div_pow_le_card {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i, Fintype.card (Λ i) = r) (piece : ∀ i, Λ i → κ)
    (light : ∀ j, ∑ i, #{x | piece i x = j} ≤ r)
    (hC : ∀ i j x y, i ≠ j → C i j x y → piece i x = piece j y) :
    (r : ℝ) ^ Fintype.card ι *
      ((Fintype.card ι).factorial / (Fintype.card ι : ℝ) ^ Fintype.card ι) ≤
        #{f : ∀ i, Λ i | ∀ i j, i ≠ j → ¬ C i j (f i) (f j)} :=
  Pieces.pow_mul_factorial_div_pow_le_card hr hcard piece light hC

end Labels
end Pieces
end PiecesCheck

#print axioms PiecesCheck.factorial_div_pow_le_permanent
#print axioms PiecesCheck.factorial_div_pow_mul_prod_le_permanent
#print axioms PiecesCheck.factorial_div_pow_mul_prod_le_sum_injective
#print axioms PiecesCheck.factorial_div_pow_le_sum_no_conflict
#print axioms PiecesCheck.pow_mul_factorial_div_pow_le_card
