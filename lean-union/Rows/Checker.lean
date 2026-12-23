module

/-!
# The checker

For `n` rows there are `6 * n` places, with `n ≤ 5`. The place `2 * n * s + 2 * r + i` is the
position `i` of the row `r` in part `s`. A `Poly` is a sum of products of conflict indicators
`c (y p) (y q)`, with integer coefficients. The claimed identity says that a list of polynomials has
mean zero. The checker maps every product to one from a list of representatives, by a stored
permutation of the places, and collects the coefficients in one number in base `2 ^ digitBits`. The
list is divided into parts, and every part is checked in a file of its own. The numbers of the parts
must add up to zero.

This file has only definitions. The meaning is proved in `Rows.Soundness`.
-/

@[expose] public section

namespace Rows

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
def up (n p : Nat) : Nat := bif Nat.ble (2 * n) p then p + 2 * n else p

/-- Move the places of part `1` to part `2` in a polynomial. -/
def shift (n : Nat) (p : Poly) : Poly := p.map fun t ↦ (t.1, t.2.map fun e ↦ (up n e.1, up n e.2))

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

/-- An entry of a matrix, `0` outside of the lists. -/
def entry (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

/-- The sum of the products of the entries of three lists. -/
def dot : List Nat → List Int → List Int → Int
  | w :: W, a :: A, b :: B => w * (a * b) + dot W A B
  | _, _, _ => 0

/-- A quadratic form in expectations, for `n` rows. The pattern `base`, `avoid` is for the labels of
part `0`, and the functions `funs` have further labels in part `1`. The form is
`∑ j ≤ i, form i j * x i * x j`. It is a sum of squares: `den` times the form is
`∑ k, weights k * (∑ i, factors i k * x i) ^ 2`. -/
structure Block (n : Nat) where
  base : List Pair
  avoid : List Pair
  funs : List Poly
  form : List (List Int)
  den : Nat
  weights : List Nat
  factors : List (List Int)

namespace Block

variable {n : Nat} (b : Block n)

/-- The function number `i`. -/
def fn (i : Nat) : Poly := b.funs.getD i []

/-- The term of the functions `i` and `j`, with two copies of the labels that are integrated out. -/
def pair (i j : Nat) : Poly :=
  Poly.mul (Poly.pattern b.base b.avoid)
    (Poly.smul (entry b.form i j) (Poly.mul (b.fn i) (Poly.shift n (b.fn j))))

/-- The terms for the functions `i` with `lo ≤ i < lo + k` and all `j ≤ i`. -/
def rows (lo k : Nat) : List Poly :=
  (List.range' lo k).flatMap fun i ↦ (List.range' 0 (i + 1)).map (b.pair i)

/-- The places are in the right parts, and the form is the given sum of squares. -/
def valid : Bool :=
  (Nat.blt 0 b.den && Nat.ble b.weights.length b.funs.length) &&
    (Poly.below (2 * n) (Poly.pattern b.base b.avoid) && (b.funs.all (Poly.below (4 * n)) &&
      allBelow b.funs.length fun i ↦ allBelow (i + 1) fun j ↦
        decide (b.den * entry b.form i j = (bif Nat.beq j i then 1 else 2) *
          dot b.weights (b.factors.getD i []) (b.factors.getD j []))))

end Block

/-- A nonnegative multiple of the probability of a pattern. -/
structure Density where
  coeff : Nat
  base : List Pair
  avoid : List Pair

/-- The polynomial of a density. -/
def Density.poly (d : Density) : Poly := Poly.smul (d.coeff : Int) (Poly.pattern d.base d.avoid)

/-- No conflict between the first labels of the rows. -/
def goalPoly (n : Nat) : Poly :=
  Poly.pattern [] ((List.range' 0 n).flatMap fun i ↦
    (List.range' (i + 1) (n - (i + 1))).map fun j ↦ (2 * i, 2 * j))

/-- The term with the union of two neighbourhoods. -/
def slackPoly (n : Nat) : Poly :=
  Poly.mul [(1, [(0, 2), (1, 2)])] ([(1, []), (-1, [(2, 2 * n)]), (-1, [(0, 2 * n + 2)])] ++
    (List.range' 2 (n - 2)).flatMap fun r ↦ [(-1, [(0, 2 * n + 2 * r)]),
      (-1, [(2, 2 * n + 2 * r)]), (1, [(0, 2 * n + 2 * r), (2, 2 * n + 2 * r)])])

/-- For a label `x` in place `p` with conflict mass `m r` in row `r`, this polynomial stands for
`n ^ 2 * ∑ r, (m r - 1 / n) ^ 2`, with the sum over the rows without the place `0`. -/
def massOf (n p : Nat) : Poly :=
  ((List.range' 1 (n - 1)).flatMap fun r ↦
    [(((n * n : Nat) : Int), [(p, 2 * n + 2 * r), (p, 2 * n + 2 * r + 1)]),
      (-((2 * n : Nat) : Int), [(p, 2 * n + 2 * r)])]) ++ [(((n - 1 : Nat) : Int), [])]

/-- The sum of `massOf` for the first `k` places. -/
def massPoly (n k : Nat) : Poly := (List.range' 0 k).flatMap (massOf n)

/-- The terms that are not squares or probabilities of patterns: `-scale` times the polynomial
`goalPoly`, the constant `scale * a / b`, and `slack` times the polynomial `slackPoly`. -/
def headTerms (n a b scale slack : Nat) : List Poly :=
  [Poly.smul (-(scale : Int)) (goalPoly n), [(((a * (scale / b) : Nat) : Int), [])],
    Poly.smul (slack : Int) (slackPoly n)]

/-- The digit number `p` of `x` in base `32`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 5 p)) 32

/-- The row of a place. -/
def rowOf (n p : Nat) : Nat := Nat.mod (Nat.div p 2) n

/-- A number for the unordered pair `p`, `q`. -/
def code (n p q : Nat) : Nat :=
  bif Nat.ble p q then Nat.add (Nat.mul (6 * n) p) q else Nat.add (Nat.mul (6 * n) q) p

/-- The set of pairs, moved by the permutation `x`, as a number in base `2`. -/
def maskOf (n x : Nat) : List Pair → Nat
  | [] => 0
  | e :: L => Nat.lor (maskOf n x L) (Nat.shiftLeft 1 (code n (digit x e.1) (digit x e.2)))

/-- A binary tree with numbers at the leaves. -/
inductive Table where
  | leaf (a : Nat)
  | node (l r : Table)

/-- The number at the end of the path given by the binary digits of `i`. -/
def Table.get : Table → Nat → Nat
  | .leaf a, _ => a
  | .node l r, i => bif Nat.beq (Nat.mod i 2) 0 then l.get (Nat.div i 2) else r.get (Nat.div i 2)

/-- The representatives and the permutations with their inverses, for `n` rows. -/
structure Frame (n : Nat) where
  reps : Table
  numReps : Nat
  places : Table
  placesInv : Table
  numPerms : Nat
  digitBits : Nat

namespace Frame

variable {n : Nat} (F : Frame n)

/-- The permutation number `j` is a permutation of the places along a permutation of the rows. -/
def permValid (j : Nat) : Bool :=
  allBelow (6 * n) fun p ↦ Nat.blt (digit (F.places.get j) p) (6 * n) &&
    (Nat.beq (digit (F.placesInv.get j) (digit (F.places.get j) p)) p &&
      Nat.beq (rowOf n (digit (F.places.get j) p))
        (rowOf n (digit (F.places.get j) (Nat.mul 2 (rowOf n p)))))

/-- All permutations are correct. -/
def valid : Bool := allBelow F.numPerms F.permValid

/-- Every product is mapped to its representative. The digits of `w` in base `4096` are the numbers
of the representative and of the permutation. -/
def matched : Poly → Nat → Bool
  | [], _ => true
  | t :: p, w =>
    let i := Nat.mod w 4096
    let j := Nat.mod (Nat.div w 4096) 4096
    (Nat.blt i F.numReps && (Nat.blt j F.numPerms &&
      Nat.beq (maskOf n (F.places.get j) t.2) (F.reps.get i))) && matched p (Nat.div w 16777216)

/-- The collected values of `f` at the coefficients. -/
def total (f : Int → Nat) : Poly → Nat → Nat
  | [], _ => 0
  | t :: p, w => Nat.add (Nat.shiftLeft (f t.1) (Nat.mul F.digitBits (Nat.mod w 4096)))
      (total f p (Nat.div w 16777216))

/-- The sum of `total` over a list of polynomials, with one number `w` for each. -/
def totals (f : Int → Nat) : List Poly → List Nat → Nat
  | [], _ => 0
  | p :: l, W => Nat.add (F.total f p (W.headD 0)) (totals f l W.tail)

/-- All polynomials of a list are matched. -/
def allMatched : List Poly → List Nat → Bool
  | [], _ => true
  | p :: l, W => (p.below (6 * n) && F.matched p (W.headD 0)) && allMatched l W.tail

end Frame

/-- The sum of the sizes. -/
def sizes : List Poly → Nat
  | [] => 0
  | p :: l => Nat.add p.size (sizes l)

/-- The check of one part: the collected coefficients are the digits of `value`, and the sum of
their absolute values is at most `bound`. -/
def Frame.check {n : Nat} (F : Frame n) (l : List Poly) (W : List Nat) (value : Int)
    (bound : Nat) : Bool :=
  F.allMatched l W && (Nat.ble (sizes l) bound &&
    decide (((F.totals Int.toNat l W : Nat) : Int) -
      ((F.totals (fun a ↦ (-a).toNat) l W : Nat) : Int) = value))

end Rows
