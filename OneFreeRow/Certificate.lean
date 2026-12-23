module

public import OneFreeRow.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The certificate for three rows

Three estimates for three rows of labels imply a lower bound for the number of independent choices.
The proof is one polynomial identity. In variables whose sums are `1`, the goal, multiplied by a
polynomial with positive coefficients, minus multiples of the three estimates with positive
coefficients, has only nonnegative coefficients. The kernel checks this with the method of
`OneFreeRow.Coefficients`.

The variables are the three deficits, then `50 / 49 * c₁`, `50 / 49 * c₂`, `50 / 49 * c₃` and
`(100 * u - 1) / 49`, then `t₁, t₂, t₃` and `D`. All polynomials are homogeneous in the first three
and in the next four variables.
-/

@[expose] public section

namespace OneFreeRow.Certificate

open Poly

/-- The sum of the first three variables; it is `1`. -/
def sumA : List Monomial :=
  [(1, [1]), (1, [0, 1]), (1, [0, 0, 1])]

/-- The sum of the next four variables; it is `1`. -/
def sumC : List Monomial :=
  [(1, [0, 0, 0, 1]), (1, [0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 1])]

/-- The number `100 * u`. -/
def hundredU : List Monomial :=
  [(1, [0, 0, 0, 1]), (1, [0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 1]), (50, [0, 0, 0, 0, 0, 0, 1])]

/-- The mass of the triples with at least two conflicts, times `60000`. -/
def triangles : List Monomial :=
  [(60000, [0, 0, 0, 0, 0, 0, 0, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 0, 1]),
    (60000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (120000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The number `100 * p₁`. -/
def link₁ : List Monomial :=
  [(199, [1, 0, 0, 1]), (101, [1, 0, 0, 0, 1]), (101, [1, 0, 0, 0, 0, 1]),
    (150, [1, 0, 0, 0, 0, 0, 1]), (99, [0, 1, 0, 1]), (1, [0, 1, 0, 0, 1]), (1, [0, 1, 0, 0, 0, 1]),
    (50, [0, 1, 0, 0, 0, 0, 1]), (99, [0, 0, 1, 1]), (1, [0, 0, 1, 0, 1]), (1, [0, 0, 1, 0, 0, 1]),
    (50, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 - p₁)`. -/
def coLink₁ : List Monomial :=
  [(-99, [1, 0, 0, 1]), (-1, [1, 0, 0, 0, 1]), (-1, [1, 0, 0, 0, 0, 1]),
    (-50, [1, 0, 0, 0, 0, 0, 1]), (1, [0, 1, 0, 1]), (99, [0, 1, 0, 0, 1]),
    (99, [0, 1, 0, 0, 0, 1]), (50, [0, 1, 0, 0, 0, 0, 1]), (1, [0, 0, 1, 1]), (99, [0, 0, 1, 0, 1]),
    (99, [0, 0, 1, 0, 0, 1]), (50, [0, 0, 1, 0, 0, 0, 1])]

/-- The second factor of the first estimate, times `100`. -/
def cofactor₁ : List Monomial :=
  [(99, [1, 0, 0, 1]), (99, [1, 0, 0, 0, 1]), (99, [1, 0, 0, 0, 0, 1]), (50, [1, 0, 0, 0, 0, 0, 1]),
    (100, [0, 1, 0, 1]), (198, [0, 1, 0, 0, 1]), (198, [0, 1, 0, 0, 0, 1]),
    (100, [0, 1, 0, 0, 0, 0, 1]), (100, [0, 0, 1, 1]), (198, [0, 0, 1, 0, 1]),
    (198, [0, 0, 1, 0, 0, 1]), (100, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 + a₁ + c₁)`. -/
def excess₁ : List Monomial :=
  [(298, [1, 0, 0, 1]), (200, [1, 0, 0, 0, 1]), (200, [1, 0, 0, 0, 0, 1]),
    (200, [1, 0, 0, 0, 0, 0, 1]), (198, [0, 1, 0, 1]), (100, [0, 1, 0, 0, 1]),
    (100, [0, 1, 0, 0, 0, 1]), (100, [0, 1, 0, 0, 0, 0, 1]), (198, [0, 0, 1, 1]),
    (100, [0, 0, 1, 0, 1]), (100, [0, 0, 1, 0, 0, 1]), (100, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * p₂`. -/
def link₂ : List Monomial :=
  [(1, [1, 0, 0, 1]), (99, [1, 0, 0, 0, 1]), (1, [1, 0, 0, 0, 0, 1]), (50, [1, 0, 0, 0, 0, 0, 1]),
    (101, [0, 1, 0, 1]), (199, [0, 1, 0, 0, 1]), (101, [0, 1, 0, 0, 0, 1]),
    (150, [0, 1, 0, 0, 0, 0, 1]), (1, [0, 0, 1, 1]), (99, [0, 0, 1, 0, 1]), (1, [0, 0, 1, 0, 0, 1]),
    (50, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 - p₂)`. -/
def coLink₂ : List Monomial :=
  [(99, [1, 0, 0, 1]), (1, [1, 0, 0, 0, 1]), (99, [1, 0, 0, 0, 0, 1]), (50, [1, 0, 0, 0, 0, 0, 1]),
    (-1, [0, 1, 0, 1]), (-99, [0, 1, 0, 0, 1]), (-1, [0, 1, 0, 0, 0, 1]),
    (-50, [0, 1, 0, 0, 0, 0, 1]), (99, [0, 0, 1, 1]), (1, [0, 0, 1, 0, 1]),
    (99, [0, 0, 1, 0, 0, 1]), (50, [0, 0, 1, 0, 0, 0, 1])]

/-- The second factor of the first estimate, times `100`. -/
def cofactor₂ : List Monomial :=
  [(198, [1, 0, 0, 1]), (100, [1, 0, 0, 0, 1]), (198, [1, 0, 0, 0, 0, 1]),
    (100, [1, 0, 0, 0, 0, 0, 1]), (99, [0, 1, 0, 1]), (99, [0, 1, 0, 0, 1]),
    (99, [0, 1, 0, 0, 0, 1]), (50, [0, 1, 0, 0, 0, 0, 1]), (198, [0, 0, 1, 1]),
    (100, [0, 0, 1, 0, 1]), (198, [0, 0, 1, 0, 0, 1]), (100, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 + a₂ + c₂)`. -/
def excess₂ : List Monomial :=
  [(100, [1, 0, 0, 1]), (198, [1, 0, 0, 0, 1]), (100, [1, 0, 0, 0, 0, 1]),
    (100, [1, 0, 0, 0, 0, 0, 1]), (200, [0, 1, 0, 1]), (298, [0, 1, 0, 0, 1]),
    (200, [0, 1, 0, 0, 0, 1]), (200, [0, 1, 0, 0, 0, 0, 1]), (100, [0, 0, 1, 1]),
    (198, [0, 0, 1, 0, 1]), (100, [0, 0, 1, 0, 0, 1]), (100, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * p₃`. -/
def link₃ : List Monomial :=
  [(1, [1, 0, 0, 1]), (1, [1, 0, 0, 0, 1]), (99, [1, 0, 0, 0, 0, 1]), (50, [1, 0, 0, 0, 0, 0, 1]),
    (1, [0, 1, 0, 1]), (1, [0, 1, 0, 0, 1]), (99, [0, 1, 0, 0, 0, 1]), (50, [0, 1, 0, 0, 0, 0, 1]),
    (101, [0, 0, 1, 1]), (101, [0, 0, 1, 0, 1]), (199, [0, 0, 1, 0, 0, 1]),
    (150, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 - p₃)`. -/
def coLink₃ : List Monomial :=
  [(99, [1, 0, 0, 1]), (99, [1, 0, 0, 0, 1]), (1, [1, 0, 0, 0, 0, 1]), (50, [1, 0, 0, 0, 0, 0, 1]),
    (99, [0, 1, 0, 1]), (99, [0, 1, 0, 0, 1]), (1, [0, 1, 0, 0, 0, 1]), (50, [0, 1, 0, 0, 0, 0, 1]),
    (-1, [0, 0, 1, 1]), (-1, [0, 0, 1, 0, 1]), (-99, [0, 0, 1, 0, 0, 1]),
    (-50, [0, 0, 1, 0, 0, 0, 1])]

/-- The second factor of the first estimate, times `100`. -/
def cofactor₃ : List Monomial :=
  [(198, [1, 0, 0, 1]), (198, [1, 0, 0, 0, 1]), (100, [1, 0, 0, 0, 0, 1]),
    (100, [1, 0, 0, 0, 0, 0, 1]), (198, [0, 1, 0, 1]), (198, [0, 1, 0, 0, 1]),
    (100, [0, 1, 0, 0, 0, 1]), (100, [0, 1, 0, 0, 0, 0, 1]), (99, [0, 0, 1, 1]),
    (99, [0, 0, 1, 0, 1]), (99, [0, 0, 1, 0, 0, 1]), (50, [0, 0, 1, 0, 0, 0, 1])]

/-- The number `100 * (1 + a₃ + c₃)`. -/
def excess₃ : List Monomial :=
  [(100, [1, 0, 0, 1]), (100, [1, 0, 0, 0, 1]), (198, [1, 0, 0, 0, 0, 1]),
    (100, [1, 0, 0, 0, 0, 0, 1]), (100, [0, 1, 0, 1]), (100, [0, 1, 0, 0, 1]),
    (198, [0, 1, 0, 0, 0, 1]), (100, [0, 1, 0, 0, 0, 0, 1]), (200, [0, 0, 1, 1]),
    (200, [0, 0, 1, 0, 1]), (298, [0, 0, 1, 0, 0, 1]), (200, [0, 0, 1, 0, 0, 0, 1])]

/-- `60000 * (Z - (1 - 2 * u / 3 + u ^ 2 / 6))`. -/
def goal : Poly := sum [
  [[(-200, [])], sumA, sumA, sumA, sumC, hundredU],
  [[(-1, [])], sumA, sumA, sumA, hundredU, hundredU],
  [[(-60000, [1, 1, 1])], sumC, sumC],
  [[(58800, [1, 0, 0, 1]), (58800, [0, 1, 0, 0, 1]), (58800, [0, 0, 1, 0, 0, 1])], sumA, sumA,
    sumC],
  [triangles, sumA, sumA, sumA, sumC, sumC]]

/-- `60000` times the difference in the first estimate for row 1. -/
def first₁ : Poly := add goal (sum [
  [[(60000, [])], sumA, sumA, sumA, sumC, sumC],
  [[(-400, [])], sumA, sumA, sumA, sumC, hundredU],
  [sumA, sumA, sumA, hundredU, hundredU],
  [[(-6, [])], sumA, link₁, cofactor₁]])

/-- `60000` times the difference in the first estimate for row 2. -/
def first₂ : Poly := add goal (sum [
  [[(60000, [])], sumA, sumA, sumA, sumC, sumC],
  [[(-400, [])], sumA, sumA, sumA, sumC, hundredU],
  [sumA, sumA, sumA, hundredU, hundredU],
  [[(-6, [])], sumA, link₂, cofactor₂]])

/-- `60000` times the difference in the first estimate for row 3. -/
def first₃ : Poly := add goal (sum [
  [[(60000, [])], sumA, sumA, sumA, sumC, sumC],
  [[(-400, [])], sumA, sumA, sumA, sumC, hundredU],
  [sumA, sumA, sumA, hundredU, hundredU],
  [[(-6, [])], sumA, link₃, cofactor₃]])

/-- `60000` times the difference in the second estimate for row 1. -/
def second₁ : Poly := sum [
  [[(60000, [0, 0, 0, 0, 0, 0, 0, 0, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (120000, [0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1])], sumA, sumA, sumC, sumC],
  [[(58800, [0, 0, 0, 0, 1]), (58800, [0, 0, 0, 0, 0, 1])], sumA, sumA, sumC],
  [[(-28812, [0, 0, 0, 0, 2]), (-28812, [0, 0, 0, 0, 0, 2])], sumA, sumA],
  [[(-6, [])], link₁, coLink₁]]

/-- `60000` times the difference in the second estimate for row 2. -/
def second₂ : Poly := sum [
  [[(60000, [0, 0, 0, 0, 0, 0, 0, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (120000, [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1])], sumA, sumA, sumC, sumC],
  [[(58800, [0, 0, 0, 1]), (58800, [0, 0, 0, 0, 0, 1])], sumA, sumA, sumC],
  [[(-28812, [0, 0, 0, 2]), (-28812, [0, 0, 0, 0, 0, 2])], sumA, sumA],
  [[(-6, [])], link₂, coLink₂]]

/-- `60000` times the difference in the second estimate for row 3. -/
def second₃ : Poly := sum [
  [[(60000, [0, 0, 0, 0, 0, 0, 0, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 0, 1]), (120000, [0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1])], sumA, sumA, sumC, sumC],
  [[(58800, [0, 0, 0, 1]), (58800, [0, 0, 0, 0, 1])], sumA, sumA, sumC],
  [[(-28812, [0, 0, 0, 2]), (-28812, [0, 0, 0, 0, 2])], sumA, sumA],
  [[(-6, [])], link₃, coLink₃]]

/-- `60000` times the difference in the third estimate. -/
def third : Poly := sum [
  [[(600, [0, 0, 0, 0, 0, 0, 0, 1]), (600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])], sumA, sumC,
    excess₁],
  [[(600, [0, 0, 0, 0, 0, 0, 0, 0, 1]), (600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])], sumA, sumC,
    excess₂],
  [[(600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])], sumA, sumC,
    excess₃],
  [[(60000, [0, 0, 0, 0, 0, 0, 0, 1, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1]),
      (120000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]), (60000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
      (120000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]), (120000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
      (180000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]), (-90000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])],
    sumA, sumA, sumC, sumC],
  [[(58800, [0, 0, 0, 1]), (58800, [0, 0, 0, 0, 1]), (58800, [0, 0, 0, 0, 0, 1])], sumA, sumA,
    sumC],
  [[(-28812, [0, 0, 0, 2]), (-28812, [0, 0, 0, 0, 2]), (-28812, [0, 0, 0, 0, 0, 2])],
    sumA, sumA],
  [[(-6, [])], link₁, coLink₁],
  [[(-6, [])], link₂, coLink₂],
  [[(-6, [])], link₃, coLink₃]]

/-- The weights of the goal. -/
def weightGoal : List Monomial :=
  [(25, [2, 0, 0, 1, 1, 0, 0, 0, 0, 1]), (25, [2, 0, 0, 1, 0, 1, 0, 0, 1]),
    (206, [2, 0, 0, 1, 0, 0, 1, 1]), (76, [2, 0, 0, 0, 1, 1, 0, 1]),
    (170, [2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1]), (3050, [2, 0, 0, 0, 1, 1]),
    (1300, [2, 0, 0, 0, 1, 0, 1, 0, 0, 1]), (907, [2, 0, 0, 0, 1, 0, 1]),
    (1300, [2, 0, 0, 0, 0, 1, 1, 0, 1]), (907, [2, 0, 0, 0, 0, 1, 1]),
    (248, [2, 0, 0, 0, 0, 0, 2, 1]), (53, [2, 0, 0, 0, 0, 0, 2, 0, 1]),
    (53, [2, 0, 0, 0, 0, 0, 2, 0, 0, 1]), (124, [2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1]),
    (458, [2, 0, 0, 0, 0, 0, 2]), (607, [1, 1, 0, 2, 0, 0, 0, 1]),
    (229, [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1]), (2658, [1, 1, 0, 1, 0, 1]),
    (978, [1, 1, 0, 1, 0, 0, 1, 0, 1]), (1463, [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1]),
    (1513, [1, 1, 0, 1, 0, 0, 1]), (607, [1, 1, 0, 0, 2, 0, 0, 0, 1]),
    (229, [1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1]), (2658, [1, 1, 0, 0, 1, 1]),
    (978, [1, 1, 0, 0, 1, 0, 1, 1]), (1463, [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1]),
    (1513, [1, 1, 0, 0, 1, 0, 1]), (724, [1, 1, 0, 0, 0, 2, 0, 1]),
    (724, [1, 1, 0, 0, 0, 2, 0, 0, 1]), (800, [1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1]),
    (3106, [1, 1, 0, 0, 0, 2]), (1350, [1, 1, 0, 0, 0, 1, 1, 0, 0, 1]),
    (834, [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1]), (1686, [1, 1, 0, 0, 0, 1, 1]),
    (922, [1, 1, 0, 0, 0, 0, 2, 1]), (922, [1, 1, 0, 0, 0, 0, 2, 0, 1]),
    (112, [1, 1, 0, 0, 0, 0, 2, 0, 0, 1]), (572, [1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1]),
    (382, [1, 1, 0, 0, 0, 0, 2]), (607, [1, 0, 1, 2, 0, 0, 0, 1]),
    (229, [1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 1]), (2658, [1, 0, 1, 1, 1]),
    (978, [1, 0, 1, 1, 0, 0, 1, 0, 0, 1]), (1463, [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1]),
    (1513, [1, 0, 1, 1, 0, 0, 1]), (724, [1, 0, 1, 0, 2, 0, 0, 1]),
    (724, [1, 0, 1, 0, 2, 0, 0, 0, 0, 1]), (800, [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1]),
    (3106, [1, 0, 1, 0, 2]), (2658, [1, 0, 1, 0, 1, 1]), (1350, [1, 0, 1, 0, 1, 0, 1, 0, 1]),
    (834, [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]), (1686, [1, 0, 1, 0, 1, 0, 1]),
    (607, [1, 0, 1, 0, 0, 2, 0, 0, 0, 1]), (229, [1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1]),
    (978, [1, 0, 1, 0, 0, 1, 1, 1]), (1463, [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1]),
    (1513, [1, 0, 1, 0, 0, 1, 1]), (922, [1, 0, 1, 0, 0, 0, 2, 1]),
    (112, [1, 0, 1, 0, 0, 0, 2, 0, 1]), (922, [1, 0, 1, 0, 0, 0, 2, 0, 0, 1]),
    (572, [1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1]), (382, [1, 0, 1, 0, 0, 0, 2]),
    (25, [0, 2, 0, 1, 1, 0, 0, 0, 0, 1]), (76, [0, 2, 0, 1, 0, 1, 0, 0, 1]),
    (170, [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1]), (3050, [0, 2, 0, 1, 0, 1]),
    (1300, [0, 2, 0, 1, 0, 0, 1, 0, 0, 1]), (907, [0, 2, 0, 1, 0, 0, 1]),
    (25, [0, 2, 0, 0, 1, 1, 0, 1]), (206, [0, 2, 0, 0, 1, 0, 1, 0, 1]),
    (1300, [0, 2, 0, 0, 0, 1, 1, 1]), (907, [0, 2, 0, 0, 0, 1, 1]), (53, [0, 2, 0, 0, 0, 0, 2, 1]),
    (248, [0, 2, 0, 0, 0, 0, 2, 0, 1]), (53, [0, 2, 0, 0, 0, 0, 2, 0, 0, 1]),
    (124, [0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1]), (458, [0, 2, 0, 0, 0, 0, 2]),
    (724, [0, 1, 1, 2, 0, 0, 0, 0, 1]), (724, [0, 1, 1, 2, 0, 0, 0, 0, 0, 1]),
    (800, [0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1]), (3106, [0, 1, 1, 2]), (2658, [0, 1, 1, 1, 1]),
    (2658, [0, 1, 1, 1, 0, 1]), (1350, [0, 1, 1, 1, 0, 0, 1, 1]),
    (834, [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1]), (1686, [0, 1, 1, 1, 0, 0, 1]),
    (607, [0, 1, 1, 0, 2, 0, 0, 0, 1]), (229, [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 1]),
    (978, [0, 1, 1, 0, 1, 0, 1, 0, 0, 1]), (1463, [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1]),
    (1513, [0, 1, 1, 0, 1, 0, 1]), (607, [0, 1, 1, 0, 0, 2, 0, 0, 0, 1]),
    (229, [0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1]), (978, [0, 1, 1, 0, 0, 1, 1, 0, 1]),
    (1463, [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1]), (1513, [0, 1, 1, 0, 0, 1, 1]),
    (112, [0, 1, 1, 0, 0, 0, 2, 1]), (922, [0, 1, 1, 0, 0, 0, 2, 0, 1]),
    (922, [0, 1, 1, 0, 0, 0, 2, 0, 0, 1]), (572, [0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 1]),
    (382, [0, 1, 1, 0, 0, 0, 2]), (76, [0, 0, 2, 1, 1, 0, 0, 0, 0, 1]),
    (170, [0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1]), (3050, [0, 0, 2, 1, 1]),
    (25, [0, 0, 2, 1, 0, 1, 0, 0, 1]), (1300, [0, 0, 2, 1, 0, 0, 1, 0, 1]),
    (907, [0, 0, 2, 1, 0, 0, 1]), (25, [0, 0, 2, 0, 1, 1, 0, 1]), (1300, [0, 0, 2, 0, 1, 0, 1, 1]),
    (907, [0, 0, 2, 0, 1, 0, 1]), (206, [0, 0, 2, 0, 0, 1, 1, 0, 0, 1]),
    (53, [0, 0, 2, 0, 0, 0, 2, 1]), (53, [0, 0, 2, 0, 0, 0, 2, 0, 1]),
    (248, [0, 0, 2, 0, 0, 0, 2, 0, 0, 1]), (124, [0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1]),
    (458, [0, 0, 2, 0, 0, 0, 2])]

/-- The weights of the first estimate for row 1. -/
def weightL₁ : List Monomial :=
  [(148, [2, 0, 0, 1, 0, 0, 1]), (1968, [2, 0, 0, 0, 1, 1]), (754, [2, 0, 0, 0, 1, 0, 1]),
    (754, [2, 0, 0, 0, 0, 1, 1]), (246, [2, 0, 0, 0, 0, 0, 2, 1]), (452, [2, 0, 0, 0, 0, 0, 2]),
    (758, [1, 1, 0, 0, 0, 0, 2, 1]), (758, [1, 0, 1, 0, 0, 0, 2, 1]), (380, [0, 1, 1, 1, 1]),
    (380, [0, 1, 1, 1, 0, 1]), (650, [0, 1, 1, 1, 0, 0, 1])]

/-- The weights of the first estimate for row 2. -/
def weightL₂ : List Monomial :=
  [(758, [1, 1, 0, 0, 0, 0, 2, 0, 1]), (380, [1, 0, 1, 1, 1]), (380, [1, 0, 1, 0, 1, 1]),
    (650, [1, 0, 1, 0, 1, 0, 1]), (1968, [0, 2, 0, 1, 0, 1]), (754, [0, 2, 0, 1, 0, 0, 1]),
    (148, [0, 2, 0, 0, 1, 0, 1]), (754, [0, 2, 0, 0, 0, 1, 1]), (246, [0, 2, 0, 0, 0, 0, 2, 0, 1]),
    (452, [0, 2, 0, 0, 0, 0, 2]), (758, [0, 1, 1, 0, 0, 0, 2, 0, 1])]

/-- The weights of the first estimate for row 3. -/
def weightL₃ : List Monomial :=
  [(380, [1, 1, 0, 1, 0, 1]), (380, [1, 1, 0, 0, 1, 1]), (650, [1, 1, 0, 0, 0, 1, 1]),
    (758, [1, 0, 1, 0, 0, 0, 2, 0, 0, 1]), (758, [0, 1, 1, 0, 0, 0, 2, 0, 0, 1]),
    (1968, [0, 0, 2, 1, 1]), (754, [0, 0, 2, 1, 0, 0, 1]), (754, [0, 0, 2, 0, 1, 0, 1]),
    (148, [0, 0, 2, 0, 0, 1, 1]), (246, [0, 0, 2, 0, 0, 0, 2, 0, 0, 1]),
    (452, [0, 0, 2, 0, 0, 0, 2])]

/-- The weights of the third estimate. -/
def weightP : List Monomial :=
  [(30, [3, 0, 0, 0, 0, 0, 2]), (735, [2, 1, 0, 1, 0, 0, 1]), (124, [2, 1, 0, 0, 1, 1]),
    (681, [2, 1, 0, 0, 1, 0, 1]), (25, [2, 1, 0, 0, 0, 2]), (894, [2, 1, 0, 0, 0, 1, 1]),
    (312, [2, 1, 0, 0, 0, 0, 2]), (735, [2, 0, 1, 1, 0, 0, 1]), (25, [2, 0, 1, 0, 2]),
    (124, [2, 0, 1, 0, 1, 1]), (894, [2, 0, 1, 0, 1, 0, 1]), (681, [2, 0, 1, 0, 0, 1, 1]),
    (312, [2, 0, 1, 0, 0, 0, 2]), (124, [1, 2, 0, 1, 0, 1]), (681, [1, 2, 0, 1, 0, 0, 1]),
    (735, [1, 2, 0, 0, 1, 0, 1]), (25, [1, 2, 0, 0, 0, 2]), (894, [1, 2, 0, 0, 0, 1, 1]),
    (312, [1, 2, 0, 0, 0, 0, 2]), (1446, [1, 1, 1, 2]), (2688, [1, 1, 1, 1, 0, 0, 1]),
    (1446, [1, 1, 1, 0, 2]), (2688, [1, 1, 1, 0, 1, 0, 1]), (1446, [1, 1, 1, 0, 0, 2]),
    (2688, [1, 1, 1, 0, 0, 1, 1]), (1020, [1, 1, 1, 0, 0, 0, 2]), (124, [1, 0, 2, 1, 1]),
    (681, [1, 0, 2, 1, 0, 0, 1]), (25, [1, 0, 2, 0, 2]), (894, [1, 0, 2, 0, 1, 0, 1]),
    (735, [1, 0, 2, 0, 0, 1, 1]), (312, [1, 0, 2, 0, 0, 0, 2]), (30, [0, 3, 0, 0, 0, 0, 2]),
    (25, [0, 2, 1, 2]), (124, [0, 2, 1, 1, 0, 1]), (894, [0, 2, 1, 1, 0, 0, 1]),
    (735, [0, 2, 1, 0, 1, 0, 1]), (681, [0, 2, 1, 0, 0, 1, 1]), (312, [0, 2, 1, 0, 0, 0, 2]),
    (25, [0, 1, 2, 2]), (124, [0, 1, 2, 1, 1]), (894, [0, 1, 2, 1, 0, 0, 1]),
    (681, [0, 1, 2, 0, 1, 0, 1]), (735, [0, 1, 2, 0, 0, 1, 1]), (312, [0, 1, 2, 0, 0, 0, 2]),
    (30, [0, 0, 3, 0, 0, 0, 2])]

/-- The weights of the second estimate for row 1. -/
def weightW₁ : List Monomial :=
  [(142, [1, 2, 0, 2]), (142, [1, 0, 2, 2]), (17, [0, 3, 0, 2]), (2357, [0, 2, 1, 2]),
    (2377, [0, 2, 1, 1, 1]), (2357, [0, 1, 2, 2]), (2377, [0, 1, 2, 1, 0, 1]), (17, [0, 0, 3, 2])]

/-- The weights of the second estimate for row 2. -/
def weightW₂ : List Monomial :=
  [(17, [3, 0, 0, 0, 2]), (142, [2, 1, 0, 0, 2]), (2377, [2, 0, 1, 1, 1]), (2357, [2, 0, 1, 0, 2]),
    (2357, [1, 0, 2, 0, 2]), (2377, [1, 0, 2, 0, 1, 1]), (142, [0, 1, 2, 0, 2]),
    (17, [0, 0, 3, 0, 2])]

/-- The weights of the second estimate for row 3. -/
def weightW₃ : List Monomial :=
  [(17, [3, 0, 0, 0, 0, 2]), (2377, [2, 1, 0, 1, 0, 1]), (2357, [2, 1, 0, 0, 0, 2]),
    (142, [2, 0, 1, 0, 0, 2]), (2377, [1, 2, 0, 0, 1, 1]), (2357, [1, 2, 0, 0, 0, 2]),
    (17, [0, 3, 0, 0, 0, 2]), (142, [0, 2, 1, 0, 0, 2])]

/-- The goal, times its weights, minus the three estimates, times their weights. -/
def remainder : Poly :=
  add (mul [(48, [])] (mul sumA (mul sumA (mul sumC (mul sumC goal))))) <|
  add (mul weightGoal goal) <|
  add (mul (neg weightL₁) first₁) <| add (mul (neg weightL₂) first₂) <|
  add (mul (neg weightL₃) first₃) <| add (mul (neg weightW₁) second₁) <|
  add (mul (neg weightW₂) second₂) <| add (mul (neg weightW₃) second₃) <|
  mul (neg weightP) third

theorem check_remainder : check remainder = true := by decide +kernel

section

variable {x : ℕ → ℝ} (hA : x 0 + x 1 + x 2 = 1) (hC : x 3 + x 4 + x 5 + x 6 = 1)
include hA hC

omit hC in
private theorem value_sumA : value x sumA = 1 := by
  rw [← hA]
  simp only [sumA, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.reduceAdd]
  push_cast; ring

omit hA in
private theorem value_sumC : value x sumC = 1 := by
  rw [← hC]
  simp only [sumC, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.reduceAdd]
  push_cast; ring

omit hA hC in
private theorem value_hundredU : value x hundredU = x 3 + x 4 + x 5 + 50 * x 6 := by
  simp only [hundredU, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.reduceAdd]
  push_cast; ring

omit hA hC in
private theorem value_triangles : value x triangles = 60000 * (x 7 + x 8 + x 9 + 2 * x 10) := by
  simp only [triangles, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.reduceAdd]
  push_cast; ring

private theorem value_link₁ : value x link₁ =
    (x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3 := by
  have h : value x link₁ =
      (x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 0 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 3 * (x 0 + x 1 + x 2) := by
    simp only [link₁, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_coLink₁ : value x coLink₁ =
    100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3) := by
  have h : value x coLink₁ = 100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6)
      - ((x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 0 * (x 3 + x 4 + x 5 + x 6)
        + 98 * x 3 * (x 0 + x 1 + x 2)) := by
    simp only [coLink₁, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_cofactor₁ : value x cofactor₁ =
    (2 - x 0) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 0) * (98 * x 3) := by
  have h : value x cofactor₁ =
      (2 * (x 0 + x 1 + x 2) - x 0)
        * (100 * (x 3 + x 4 + x 5 + x 6) - (x 3 + x 4 + x 5 + 50 * x 6))
      - ((x 0 + x 1 + x 2) - x 0) * (98 * x 3) := by
    simp only [cofactor₁, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_excess₁ : value x excess₁ =
    100 * (1 + x 0) + 98 * x 3 := by
  have h : value x excess₁ =
      100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6) + 100 * x 0 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 3 * (x 0 + x 1 + x 2) := by
    simp only [excess₁, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_link₂ : value x link₂ =
    (x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4 := by
  have h : value x link₂ =
      (x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 1 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 4 * (x 0 + x 1 + x 2) := by
    simp only [link₂, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_coLink₂ : value x coLink₂ =
    100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4) := by
  have h : value x coLink₂ = 100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6)
      - ((x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 1 * (x 3 + x 4 + x 5 + x 6)
        + 98 * x 4 * (x 0 + x 1 + x 2)) := by
    simp only [coLink₂, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_cofactor₂ : value x cofactor₂ =
    (2 - x 1) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 1) * (98 * x 4) := by
  have h : value x cofactor₂ =
      (2 * (x 0 + x 1 + x 2) - x 1)
        * (100 * (x 3 + x 4 + x 5 + x 6) - (x 3 + x 4 + x 5 + 50 * x 6))
      - ((x 0 + x 1 + x 2) - x 1) * (98 * x 4) := by
    simp only [cofactor₂, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_excess₂ : value x excess₂ =
    100 * (1 + x 1) + 98 * x 4 := by
  have h : value x excess₂ =
      100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6) + 100 * x 1 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 4 * (x 0 + x 1 + x 2) := by
    simp only [excess₂, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_link₃ : value x link₃ =
    (x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5 := by
  have h : value x link₃ =
      (x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 2 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 5 * (x 0 + x 1 + x 2) := by
    simp only [link₃, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_coLink₃ : value x coLink₃ =
    100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5) := by
  have h : value x coLink₃ = 100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6)
      - ((x 3 + x 4 + x 5 + 50 * x 6) * (x 0 + x 1 + x 2) + 100 * x 2 * (x 3 + x 4 + x 5 + x 6)
        + 98 * x 5 * (x 0 + x 1 + x 2)) := by
    simp only [coLink₃, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_cofactor₃ : value x cofactor₃ =
    (2 - x 2) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 2) * (98 * x 5) := by
  have h : value x cofactor₃ =
      (2 * (x 0 + x 1 + x 2) - x 2)
        * (100 * (x 3 + x 4 + x 5 + x 6) - (x 3 + x 4 + x 5 + 50 * x 6))
      - ((x 0 + x 1 + x 2) - x 2) * (98 * x 5) := by
    simp only [cofactor₃, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem value_excess₃ : value x excess₃ =
    100 * (1 + x 2) + 98 * x 5 := by
  have h : value x excess₃ =
      100 * (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6) + 100 * x 2 * (x 3 + x 4 + x 5 + x 6)
      + 98 * x 5 * (x 0 + x 1 + x 2) := by
    simp only [excess₃, value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.reduceAdd]
    push_cast; ring
  rw [h, hA, hC]; ring

private theorem eval_goal : eval x goal =
    -200 * (x 3 + x 4 + x 5 + 50 * x 6) - (x 3 + x 4 + x 5 + 50 * x 6) ^ 2
      - 60000 * (x 0 * x 1 * x 2) + 58800 * (x 0 * x 3 + x 1 * x 4 + x 2 * x 5)
      + 60000 * (x 7 + x 8 + x 9 + 2 * x 10) := by
  rw [goal, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_hundredU, value_triangles]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  push_cast; ring

private theorem eval_first₁ : eval x first₁ =
    eval x goal + 60000 - 400 * (x 3 + x 4 + x 5 + 50 * x 6) + (x 3 + x 4 + x 5 + 50 * x 6) ^ 2
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3)
        * ((2 - x 0) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 0) * (98 * x 3)) := by
  rw [first₁, eval_add, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_hundredU,
    value_link₁ hA hC, value_cofactor₁ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

private theorem eval_first₂ : eval x first₂ =
    eval x goal + 60000 - 400 * (x 3 + x 4 + x 5 + 50 * x 6) + (x 3 + x 4 + x 5 + 50 * x 6) ^ 2
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4)
        * ((2 - x 1) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 1) * (98 * x 4)) := by
  rw [first₂, eval_add, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_hundredU,
    value_link₂ hA hC, value_cofactor₂ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

private theorem eval_first₃ : eval x first₃ =
    eval x goal + 60000 - 400 * (x 3 + x 4 + x 5 + 50 * x 6) + (x 3 + x 4 + x 5 + 50 * x 6) ^ 2
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5)
        * ((2 - x 2) * (100 - (x 3 + x 4 + x 5 + 50 * x 6)) - (1 - x 2) * (98 * x 5)) := by
  rw [first₃, eval_add, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_hundredU,
    value_link₃ hA hC, value_cofactor₃ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

private theorem eval_second₁ : eval x second₁ =
    60000 * (x 8 + x 9 + 2 * x 10) + 58800 * (x 4 + x 5)
      - 28812 * (x 4 ^ 2 + x 5 ^ 2)
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3)) := by
  rw [second₁, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_link₁ hA hC,
    value_coLink₁ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  push_cast; ring

private theorem eval_second₂ : eval x second₂ =
    60000 * (x 7 + x 9 + 2 * x 10) + 58800 * (x 3 + x 5)
      - 28812 * (x 3 ^ 2 + x 5 ^ 2)
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4)) := by
  rw [second₂, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_link₂ hA hC,
    value_coLink₂ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  push_cast; ring

private theorem eval_second₃ : eval x second₃ =
    60000 * (x 7 + x 8 + 2 * x 10) + 58800 * (x 3 + x 4)
      - 28812 * (x 3 ^ 2 + x 4 ^ 2)
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5)) := by
  rw [second₃, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_link₃ hA hC,
    value_coLink₃ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  push_cast; ring

private theorem eval_third : eval x third =
    600 * (x 10 + x 7) * (100 * (1 + x 0) + 98 * x 3)
      + 600 * (x 10 + x 8) * (100 * (1 + x 1) + 98 * x 4)
      + 600 * (x 10 + x 9) * (100 * (1 + x 2) + 98 * x 5)
      + 60000 * ((x 10 + x 7) * (x 10 + x 8) + (x 10 + x 7) * (x 10 + x 9)
        + (x 10 + x 8) * (x 10 + x 9)) - 90000 * x 10
      + 58800 * (x 3 + x 4 + x 5) - 28812 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 0 + 98 * x 3))
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 1 + 98 * x 4))
      - 6 * ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5)
        * (100 - ((x 3 + x 4 + x 5 + 50 * x 6) + 100 * x 2 + 98 * x 5)) := by
  rw [third, eval_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, value_sumA hA, value_sumC hC, value_link₁ hA hC,
    value_coLink₁ hA hC, value_excess₁ hA hC,
    value_link₂ hA hC, value_coLink₂ hA hC, value_excess₂ hA hC,
    value_link₃ hA hC, value_coLink₃ hA hC, value_excess₃ hA hC]
  simp only [value, power, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  push_cast; ring

end

/-- **The last step for three rows.** Here `a₁, a₂, a₃` are the deficits, with sum `1`, and
`c₁, c₂, c₃` the integrals of `1` minus the degree. The number `D` is the mass of the triangles, and
`D + tᵢ` is the integral of the product of the two degrees in row `i`. -/
theorem le_of_estimates {a₁ a₂ a₃ c₁ c₂ c₃ u t₁ t₂ t₃ D Z : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht₃ : 0 ≤ t₃) (hD : 0 ≤ D) (ha : a₁ + a₂ + a₃ = 1) (hc : c₁ + c₂ + c₃ = 1 - 2 * u)
    (hu : 1 / 100 ≤ u)
    (hZ : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + (t₁ + t₂ + t₃ + 2 * D))
    (hL₁ : (u + a₁ + c₁) * ((2 - a₁) * (1 - u) - (1 - a₁) * c₁) ≤ Z)
    (hL₂ : (u + a₂ + c₂) * ((2 - a₂) * (1 - u) - (1 - a₂) * c₂) ≤ Z)
    (hL₃ : (u + a₃ + c₃) * ((2 - a₃) * (1 - u) - (1 - a₃) * c₃) ≤ Z)
    (hW₁ : (u + a₁ + c₁) * (1 - (u + a₁ + c₁))
      ≤ (D + t₂) + (D + t₃) + (c₂ - c₂ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2))
    (hW₂ : (u + a₂ + c₂) * (1 - (u + a₂ + c₂))
      ≤ (D + t₁) + (D + t₃) + (c₁ - c₁ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2))
    (hW₃ : (u + a₃ + c₃) * (1 - (u + a₃ + c₃))
      ≤ (D + t₁) + (D + t₂) + (c₁ - c₁ ^ 2 / 2) + (c₂ - c₂ ^ 2 / 2))
    (hP : (u + a₁ + c₁) * (1 - (u + a₁ + c₁)) + (u + a₂ + c₂) * (1 - (u + a₂ + c₂))
        + (u + a₃ + c₃) * (1 - (u + a₃ + c₃))
      ≤ (1 + a₁ + c₁) * (D + t₁) + (1 + a₂ + c₂) * (D + t₂) + (1 + a₃ + c₃) * (D + t₃)
        + ((D + t₁) * (D + t₂) + (D + t₁) * (D + t₃) + (D + t₂) * (D + t₃)) - 3 / 2 * D
        + (c₁ - c₁ ^ 2 / 2) + (c₂ - c₂ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2)) :
    1 - 2 / 3 * u + u ^ 2 / 6 ≤ Z := by
  obtain ⟨x, hx, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ : ∃ x : ℕ → ℝ, (∀ i, 0 ≤ x i) ∧
      x 0 = a₁ ∧ x 1 = a₂ ∧ x 2 = a₃ ∧ x 3 = 50 / 49 * c₁ ∧ x 4 = 50 / 49 * c₂ ∧
      x 5 = 50 / 49 * c₃ ∧ x 6 = (100 * u - 1) / 49 ∧ x 7 = t₁ ∧ x 8 = t₂ ∧ x 9 = t₃ ∧
      x 10 = D := by
    refine ⟨fun i ↦ match i with
      | 0 => a₁ | 1 => a₂ | 2 => a₃ | 3 => 50 / 49 * c₁ | 4 => 50 / 49 * c₂ | 5 => 50 / 49 * c₃
      | 6 => (100 * u - 1) / 49 | 7 => t₁ | 8 => t₂ | 9 => t₃ | 10 => D | _ => 0, fun i ↦ ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hu' : 0 ≤ (100 * u - 1) / 49 := by linarith
    dsimp only
    split <;> first | assumption | positivity
  have hA : x 0 + x 1 + x 2 = 1 := by rw [h0, h1, h2]; exact ha
  have hC : x 3 + x 4 + x 5 + x 6 = 1 := by rw [h3, h4, h5, h6]; linarith
  have hU : x 3 + x 4 + x 5 + 50 * x 6 = 100 * u := by rw [h3, h4, h5, h6]; linarith
  have eG : eval x goal = 60000 * (Z - (1 - 2 / 3 * u + u ^ 2 / 6)) := by
    rw [eval_goal hA hC, hU, hZ, h0, h1, h2, h3, h4, h5, h7, h8, h9, h10]; ring
  have eL₁ : 0 ≤ eval x first₁ := by
    rw [eval_first₁ hA hC, eG, hU, h0, h3]; linarith
  have eL₂ : 0 ≤ eval x first₂ := by
    rw [eval_first₂ hA hC, eG, hU, h1, h4]; linarith
  have eL₃ : 0 ≤ eval x first₃ := by
    rw [eval_first₃ hA hC, eG, hU, h2, h5]; linarith
  have eW₁ : 0 ≤ eval x second₁ := by
    rw [eval_second₁ hA hC, hU, h0, h3, h4, h5, h8, h9, h10]; linarith
  have eW₂ : 0 ≤ eval x second₂ := by
    rw [eval_second₂ hA hC, hU, h1, h3, h4, h5, h7, h9, h10]; linarith
  have eW₃ : 0 ≤ eval x second₃ := by
    rw [eval_second₃ hA hC, hU, h2, h3, h4, h5, h7, h8, h10]; linarith
  have eP : 0 ≤ eval x third := by
    rw [eval_third hA hC, hU, h0, h1, h2, h3, h4, h5, h7, h8, h9, h10]; linarith
  have h := eval_nonneg hx check_remainder
  have h48 : value x [(48, [])] = 48 := by simp [value, power]
  simp only [remainder, eval_add, eval_mul, value_neg, h48, value_sumA hA, value_sumC hC,
    one_mul] at h
  have hwG : 0 ≤ value x weightGoal := value_nonneg hx (by decide)
  have h₁ := mul_nonneg (value_nonneg hx (l := weightL₁) (by decide)) eL₁
  have h₂ := mul_nonneg (value_nonneg hx (l := weightL₂) (by decide)) eL₂
  have h₃ := mul_nonneg (value_nonneg hx (l := weightL₃) (by decide)) eL₃
  have h₄ := mul_nonneg (value_nonneg hx (l := weightW₁) (by decide)) eW₁
  have h₅ := mul_nonneg (value_nonneg hx (l := weightW₂) (by decide)) eW₂
  have h₆ := mul_nonneg (value_nonneg hx (l := weightW₃) (by decide)) eW₃
  have h₇ := mul_nonneg (value_nonneg hx (l := weightP) (by decide)) eP
  have h₈ : 0 ≤ (48 + value x weightGoal) * eval x goal := by linarith
  have h₉ := (mul_nonneg_iff_of_pos_left (by linarith)).mp h₈
  rw [eG] at h₉
  linarith

end OneFreeRow.Certificate
