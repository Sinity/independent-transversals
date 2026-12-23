module

/-!
# The checker

For `n` rows there are `6 * n` places, with `n ≤ 5`. The place `2 * n * s + 2 * r + i` is the
position `i` of the row `r` in part `s`. A `Poly` is a sum of products of conflict indicators
`c (y p) (y q)`, with integer coefficients. The claimed identity says that a list of polynomials has
mean zero. The checker maps every product to one from a list of representatives, by a stored
permutation of the places, and collects the coefficients in one number in base `2 ^ digitBits`.

This file has only definitions. The meaning is proved in `ClearRows.Certificates.Soundness` and
`ClearRows.Certificates.Basic`.
-/

@[expose] public section

namespace ClearRows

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

/-- The row of a place. -/
def rowOf (n p : Nat) : Nat := Nat.mod (Nat.div p 2) n

/-- For a label `x` in place `p`, this polynomial stands for `1 - 2 * m`, where `m` is the conflict
load of `x`. The new labels are in position `i` of part `2`. -/
def slackPoly (n i : Nat) : Option Nat → Poly
  | none => [(1, [])]
  | some p => (1, []) :: (List.range' 0 n).flatMap fun r ↦
      bif Nat.beq r (rowOf n p) then [] else [(-2, [(p, 2 * n * 2 + 2 * r + i)])]

/-- The labels in some places of the parts `0` and `1` have the conflicts `base` and do not have the
conflicts `avoid`. The probability is weighted with `1 - 2 * m` for up to two of the labels. -/
structure Term where
  base : List Pair
  avoid : List Pair
  slack₀ : Option Nat
  slack₁ : Option Nat

namespace Term

/-- The polynomial of a term. -/
def poly (n : Nat) (t : Term) : Poly :=
  Poly.mul (Poly.pattern t.base t.avoid)
    (Poly.mul (slackPoly n 0 t.slack₀) (slackPoly n 1 t.slack₁))

/-- The places are in the parts `0` and `1`. -/
def valid (n : Nat) (t : Term) : Bool :=
  Poly.below (4 * n) (Poly.pattern t.base t.avoid) &&
    (t.slack₀.all (Nat.blt · (4 * n)) && t.slack₁.all (Nat.blt · (4 * n)))

/-- A multiple of a term. -/
def smul (n : Nat) (t : Term) (c : Nat) : Poly :=
  bif Nat.beq c 0 then [] else Poly.smul (c : Int) (t.poly n)

end Term

/-- The pairs of the first labels of the rows. -/
def edges : Nat → List Pair
  | 0 => []
  | n + 1 => edges n ++ (List.range' 0 n).map fun i ↦ (2 * i, 2 * n)

/-- The digit number `p` of `x` in base `32`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 5 p)) 32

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

/-- The check of an identity: every product is matched, and the collected coefficients are zero. -/
def Frame.check {n : Nat} (F : Frame n) (l : List Poly) (W : List Nat) : Bool :=
  F.allMatched l W && (Nat.blt (sizes l) (2 ^ F.digitBits) &&
    Nat.beq (F.totals Int.toNat l W) (F.totals (fun a ↦ (-a).toNat) l W))

/-- The terms of one nonnegative polynomial: `scale` times the goal is the sum of the multiples
`coeffs` of the terms. -/
structure Row where
  scale : Nat
  coeffs : List Nat

/-- A certificate for `n` rows. It has one `Row` for each goal, and the terms are shared. The number
`goalWord` tells how the products in every goal are matched, and `words` does this for the terms. -/
structure Certificate (n : Nat) where
  frame : Frame n
  terms : List Term
  goalWord : Nat
  words : List Nat
  rows : List Row

namespace Certificate

variable {n : Nat} (C : Certificate n)

/-- The polynomials in the identity for one goal. -/
def polys (goal : Poly) (r : Row) : List Poly :=
  Poly.smul (-(r.scale : Int)) goal :: List.zipWith (Term.smul n) C.terms r.coeffs

/-- The check of the row number `k`. -/
def check (goal : Poly) (k : Nat) : Bool :=
  match C.rows[k]? with
  | none => false
  | some r => Nat.blt 0 r.scale && C.frame.check (C.polys goal r) (C.goalWord :: C.words)

/-- The check of everything but the rows. -/
def valid : Bool := C.frame.valid && C.terms.all (Term.valid n)

end Certificate

end ClearRows
