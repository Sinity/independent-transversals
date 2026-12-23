/-!
# The checker

There are `24` places. The place `8 * s + 2 * r + i` is the position `i` of the row `r` in part `s`.
A `Poly` is a sum of products of conflict indicators `c (y p) (y q)`, with integer coefficients. The
checker writes the claimed identity as one polynomial, maps every product to one from a list of
representatives by a stored permutation of the places, and collects the coefficients in one number,
in base `2 ^ digitBits`. The numbers for the positive and the negative coefficients must agree.

This file has only definitions. The meaning is proved in `FourRows.Soundness`.
-/

namespace FourRows

/-- Two places `(p, q)`, for the factor `c (y p) (y q)`. -/
abbrev Pair := Nat × Nat

/-- A sum of multiples of products. -/
abbrev Poly := List (Int × List Pair)

namespace Poly

/-- The product of two polynomials. -/
def mul (p q : Poly) : Poly := p.flatMap fun s ↦ q.map fun t ↦ (s.1 * t.1, s.2 ++ t.2)

/-- A multiple of a polynomial. -/
def smul (k : Int) (p : Poly) : Poly := p.map fun t ↦ (k * t.1, t.2)

/-- The polynomial `1 - c (y p) (y q)`. -/
def free (e : Pair) : Poly := [(1, []), (-1, [e])]

/-- The indicator of conflicts for all pairs in `base` and no conflicts for the pairs in `avoid`. -/
def pattern (base avoid : List Pair) : Poly :=
  mul [(1, base)] ((avoid.map free).foldr mul [(1, [])])

/-- Move the places of part `1` to part `2`. -/
def up (p : Nat) : Nat := bif Nat.ble 8 p then p + 8 else p

/-- Move the places of part `1` to part `2` in a polynomial. -/
def shift (p : Poly) : Poly := p.map fun t ↦ (t.1, t.2.map fun e ↦ (up e.1, up e.2))

/-- The sum of `f i` for `i < k`. -/
def sumTo : Nat → (Nat → Poly) → Poly
  | 0, _ => []
  | k + 1, f => sumTo k f ++ f k

/-- All places in the polynomial are below `b`. -/
def below (b : Nat) (p : Poly) : Bool :=
  p.all fun t ↦ t.2.all fun e ↦ Nat.blt e.1 b && Nat.blt e.2 b

/-- The sum of the absolute values of the coefficients. -/
def size : Poly → Nat
  | [] => 0
  | t :: p => Nat.add t.1.natAbs (size p)

end Poly

/-- Test all numbers below the first argument. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

/-- The sum of `f i` for `i < k`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumInt k f + f k

/-- An entry of a matrix, `0` outside of the lists. -/
def entry (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

/-- A quadratic form in expectations. The pattern `base`, `avoid` is for the labels of part `0`, and
the functions `funs` have further labels in part `1`. The form is `∑ j ≤ i, form i j * x i * x j`.
It is a sum of squares: `den` times the form is `∑ k, weights k * (∑ i, factors i k * x i) ^ 2`. -/
structure Block where
  base : List Pair
  avoid : List Pair
  funs : List Poly
  form : List (List Int)
  den : Nat
  weights : List Nat
  factors : List (List Int)

namespace Block

variable (b : Block)

/-- The function number `i`. -/
def fn (i : Nat) : Poly := b.funs.getD i []

/-- The mean of the form, with two copies of the labels that are integrated out. -/
def poly : Poly :=
  Poly.mul (Poly.pattern b.base b.avoid) (Poly.sumTo b.funs.length fun i ↦
    Poly.sumTo (i + 1) fun j ↦ Poly.smul (entry b.form i j)
      (Poly.mul (b.fn i) (Poly.shift (b.fn j))))

/-- The places are in the right parts, and the form is the given sum of squares. -/
def valid : Bool :=
  Nat.blt 0 b.den && (Poly.below 8 (Poly.pattern b.base b.avoid) && (b.funs.all (Poly.below 16) &&
    allBelow b.funs.length fun i ↦ allBelow (i + 1) fun j ↦
      decide (b.den * entry b.form i j = (bif Nat.beq j i then 1 else 2) *
        sumInt b.funs.length fun k ↦
          (b.weights.getD k 0 : Nat) * (entry b.factors i k * entry b.factors j k))))

end Block

/-- A nonnegative multiple of the probability of a pattern. -/
structure Density where
  coeff : Nat
  base : List Pair
  avoid : List Pair

/-- The nonnegative terms, and the representatives and permutations for the comparison. -/
structure Certificate where
  scale : Nat
  slack : Nat
  blocks : List Block
  densities : List Density
  reps : Nat → Nat
  numReps : Nat
  places : Nat → Nat
  placesInv : Nat → Nat
  numPerms : Nat
  digitBits : Nat
  witness : Nat

/-- No conflict between the first labels of the four rows. -/
def goalPoly : Poly := Poly.pattern [] [(0, 2), (0, 4), (0, 6), (2, 4), (2, 6), (4, 6)]

/-- The term with the union of two neighbourhoods. -/
def slackPoly : Poly :=
  Poly.mul [(1, [(0, 2), (1, 2)])]
    [(1, []), (-1, [(2, 8)]), (-1, [(0, 10)]), (-1, [(0, 12)]), (-1, [(2, 12)]),
      (1, [(0, 12), (2, 12)]), (-1, [(0, 14)]), (-1, [(2, 14)]), (1, [(0, 14), (2, 14)])]

/-- For a label `x` in place `0` with conflict mass `m r` in row `r`, this polynomial stands for
`16 * ∑ r, (m r - 1 / 4) ^ 2`, with the sum over the three other rows. -/
def massPoly : Poly :=
  [(16, [(0, 10), (0, 11)]), (-8, [(0, 10)]), (16, [(0, 12), (0, 13)]), (-8, [(0, 12)]),
    (16, [(0, 14), (0, 15)]), (-8, [(0, 14)]), (3, [])]

/-- The digit number `p` of `x` in base `32`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 5 p)) 32

/-- The row of a place. -/
def rowOf (p : Nat) : Nat := Nat.mod (Nat.div p 2) 4

/-- A number for the unordered pair `p`, `q`. -/
def code (p q : Nat) : Nat :=
  bif Nat.ble p q then Nat.add (Nat.mul 24 p) q else Nat.add (Nat.mul 24 q) p

/-- The set of pairs, moved by the permutation `x`, as a number in base `2`. -/
def maskOf (x : Nat) : List Pair → Nat
  | [] => 0
  | e :: L => Nat.lor (maskOf x L) (Nat.shiftLeft 1 (code (digit x e.1) (digit x e.2)))

namespace Certificate

variable (C : Certificate)

/-- `scale` times (`3 / 32` minus the probability of no conflict) plus the nonnegative terms. -/
def poly : Poly :=
  Poly.smul (-(C.scale : Int)) goalPoly ++ ([(((3 * (C.scale / 32) : Nat) : Int), [])] ++
    (Poly.smul (C.slack : Int) slackPoly ++ (C.blocks.flatMap Block.poly ++
      C.densities.flatMap fun d ↦ Poly.smul (d.coeff : Int) (Poly.pattern d.base d.avoid))))

/-- The permutation number `j` is a permutation of the places along a permutation of the rows. -/
def permValid (j : Nat) : Bool :=
  allBelow 24 fun p ↦ Nat.blt (digit (C.places j) p) 24 &&
    (Nat.beq (digit (C.placesInv j) (digit (C.places j) p)) p &&
      Nat.beq (rowOf (digit (C.places j) p)) (rowOf (digit (C.places j) (Nat.mul 2 (rowOf p)))))

/-- Every product is mapped to its representative. -/
def matched : Poly → Nat → Bool
  | [], _ => true
  | t :: p, w =>
    let i := Nat.mod w 256
    let j := Nat.mod (Nat.div w 256) 256
    (Nat.blt i C.numReps && (Nat.blt j C.numPerms &&
      Nat.beq (maskOf (C.places j) t.2) (C.reps i))) && matched p (Nat.div w 65536)

/-- The collected values of `f` at the coefficients. -/
def total (f : Int → Nat) : Poly → Nat → Nat
  | [], _ => 0
  | t :: p, w => Nat.add (Nat.shiftLeft (f t.1) (Nat.mul C.digitBits (Nat.mod w 256)))
      (total f p (Nat.div w 65536))

/-- The complete check. -/
def valid : Bool :=
  (Nat.blt 0 C.scale && Nat.beq (Nat.mod C.scale 32) 0) && (C.blocks.all Block.valid &&
    (allBelow C.numPerms C.permValid && ((C.poly.below 24 && C.matched C.poly C.witness) &&
      (Nat.blt C.poly.size (2 ^ C.digitBits) &&
        Nat.beq (C.total Int.toNat C.poly C.witness)
          (C.total (fun a ↦ (-a).toNat) C.poly C.witness)))))

end Certificate

end FourRows
