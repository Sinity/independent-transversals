module

public import Mathlib.Data.Int.Notation

/-!
# The checker

Rows get names `0, 1, …`, at most nine, and in each row there are at most six labels, which are
called copies. The copy `k` in the row with the name `r` has the place `9 * k + r`. A `Poly` is a
sum of products of conflict indicators of two places. Its coefficients are polynomials in a number
`t`, and the number of rows is `n₀ + d * t`.

This file has only definitions. The meaning is proved in `ClearSets.FourRows.Soundness`.
-/

@[expose] public section

namespace ClearSets.FourRows

/-- Two places. -/
abbrev Pair := Nat × Nat

/-- The coefficients of a polynomial in `t`, with the constant one first. -/
abbrev Coeff := List Int

namespace Coeff

/-- The sum. -/
def add : Coeff → Coeff → Coeff
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: add a b

/-- A multiple. -/
def smul (k : Int) (a : Coeff) : Coeff := a.map (k * ·)

/-- The product. -/
def mul : Coeff → Coeff → Coeff
  | [], _ => []
  | x :: a, b => add (smul x b) (0 :: mul a b)

end Coeff

/-- A sum of multiples of products. -/
abbrev Poly := List (Coeff × List Pair)

/-- The name of the row of a place. -/
def rowOf (p : Nat) : Nat := Nat.mod p 9

/-- The place of the copy `k` in the row with the name `r`. -/
def placeAt (k r : Nat) : Nat := Nat.add (Nat.mul 9 k) r

/-- The number of rows is `n₀ + d * t`, and `names` is the number of names. -/
structure Size where
  n₀ : Nat
  d : Nat
  names : Nat

/-- The number of rows minus `r`. -/
def Size.minus (n : Size) (r : Nat) : Coeff := [(n.n₀ : Int) - (r : Int), n.d]

/-- The product with `n * (n - 1) * … * (n - m + 1)`. -/
def Coeff.falling (n : Size) : Nat → Coeff → Coeff
  | 0, a => a
  | m + 1, a => falling n m ((n.minus m).mul a)

/-- The name `r` can be used, or all rows have names below `r`. -/
def Size.room (n : Size) (r : Nat) : Bool :=
  Nat.blt r n.names || (Nat.beq r n.names && (Nat.beq n.n₀ n.names && Nat.beq n.d 0))

/-- The number of names after one more row. -/
def Size.next (n : Size) (r : Nat) : Nat := bif Nat.blt r n.names then r + 1 else r

namespace Poly

/-- A multiple. -/
def smul (a : Coeff) (p : Poly) : Poly := p.map fun s ↦ (a.mul s.1, s.2)

/-- The product with the conflict indicator of `e`. -/
def times (e : Pair) (p : Poly) : Poly := p.map fun s ↦ (s.1, e :: s.2)

/-- The product with one minus the conflict indicator of `e`. -/
def avoid (e : Pair) (p : Poly) : Poly := p ++ smul [-1] (times e p)

/-- The polynomial has only the names below `r` and the copies below `k`. -/
def low (r k : Nat) (p : Poly) : Bool :=
  p.all fun s ↦ s.2.all fun e ↦
    (Nat.blt (rowOf e.1) r && Nat.blt e.1 (9 * k)) && (Nat.blt (rowOf e.2) r && Nat.blt e.2 (9 * k))

/-- The product with the number of conflicts of the label in the place `a` with the copy `k` in all
other rows, for a polynomial with the names below `r`. -/
def joins (n : Size) (r k a : Nat) (p : Poly) : Poly :=
  ((List.range' 0 r).flatMap fun b ↦
    bif Nat.beq b (rowOf a) then [] else times (a, placeAt k b) p) ++
      bif Nat.blt r n.names then smul (n.minus r) (times (a, placeAt k r) p) else []

/-- The product with `1 - 2 * m`, where `m` is the conflict mass of the label in the place `a`. The
copy `k` is new. -/
def slack (n : Size) (r k a : Nat) (p : Poly) : Poly := p ++ smul [-2] (joins n r k a p)

/-- The product with `H`, the sum of the numbers of conflicts of all labels, for a polynomial with
the names below `r` and the copy `0`. -/
def hits (n : Size) (r : Nat) (p : Poly) : Poly :=
  ((List.range' 0 r).flatMap fun a ↦ joins n r 0 a p) ++
    bif Nat.blt r n.names then smul (n.minus r) (joins n (r + 1) 0 r p) else []

/-- The product of `n * (n - 1) * … * (n - r)` and the conflicts of the label with the name `0` with
`r` others. -/
def star (n : Size) (r : Nat) : Poly :=
  [(.falling n (r + 1) [1], (List.range' 1 r).map fun b ↦ (0, b))]

end Poly

/-- Labels in some places, with names below `rows` and copies below `copies`, have the conflicts
`base` and do not have the conflicts `none`. The probability is weighted with `1 - 2 * m` for the
labels in `slack`, where `m` is the conflict mass. -/
structure Term where
  rows : Nat
  copies : Nat
  base : List Pair
  none : List Pair
  slack : List Nat
  coeff : List Nat

namespace Term

/-- The polynomial of the conflicts. -/
def pattern (s : Term) : Poly := s.none.foldr Poly.avoid [([1], s.base)]

/-- The product with the factors for the labels in a list. Each one needs a new copy. -/
def withSlack (n : Size) : List Nat → Nat → Nat → Poly → Poly
  | [], _, _, p => p
  | a :: l, r, k, p => withSlack n l (n.next r) (k + 1) (p.slack n r k a)

/-- The condition for the names and copies. -/
def slackValid (n : Size) : List Nat → Nat → Nat → Poly → Bool
  | [], _, _, _ => true
  | a :: l, r, k, p => (p.low r k && (n.room r && Nat.blt k 6)) &&
      ((a :: l).all (fun b ↦ Nat.blt (rowOf b) r && Nat.blt b (9 * k)) &&
        slackValid n l (n.next r) (k + 1) (p.slack n r k a))

/-- The polynomial of a term, with its coefficient and the factor `n * (n - 1) * …` for its rows. -/
def poly (n : Size) (s : Term) : Poly :=
  Poly.smul (.falling n s.rows (s.coeff.map Int.ofNat))
    (withSlack n s.slack s.rows s.copies s.pattern)

/-- The condition for a term. -/
def valid (n : Size) (s : Term) : Bool :=
  Nat.ble s.rows n.names && slackValid n s.slack s.rows s.copies s.pattern

end Term

/-- The digit number `p` of `x` in base `64`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 6 p)) 64

/-- Test all numbers below the first argument. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

/-- The place has a name below `K`. -/
def isPlace (K p : Nat) : Bool := Nat.blt p 54 && Nat.blt (rowOf p) K

/-- The digits of `x.1` are a permutation of the places along a permutation of the rows, and `x.2`
is its inverse. -/
def permValid (K : Nat) (x : Nat × Nat) : Bool :=
  allBelow 6 fun k ↦ allBelow K fun r ↦
    isPlace K (digit x.1 (placeAt k r)) &&
      (Nat.beq (digit x.2 (digit x.1 (placeAt k r))) (placeAt k r) &&
        Nat.beq (rowOf (digit x.1 (placeAt k r))) (rowOf (digit x.1 r)))

/-- A number for the unordered pair `p`, `q`. -/
def code (p q : Nat) : Nat :=
  bif Nat.ble p q then Nat.add (Nat.mul 54 p) q else Nat.add (Nat.mul 54 q) p

/-- The set of pairs, moved by the permutation `x`, as a number in base `2`. -/
def maskOf (x : Nat) : List Pair → Nat
  | [] => 0
  | e :: L => Nat.lor (maskOf x L) (Nat.shiftLeft 1 (code (digit x e.1) (digit x e.2)))

/-- Collected coefficients of sets of pairs, as a search tree. -/
inductive Table where
  | nil : Table
  | node : Table → Nat → Coeff → Table → Table

/-- Add a multiple of a set of pairs. -/
def Table.insert (k : Nat) (a : Coeff) : Table → Table
  | nil => node nil k a nil
  | node l k' b r => bif Nat.beq k k' then node l k' (a.add b) r else
      bif Nat.blt k k' then node (insert k a l) k' b r else node l k' b (insert k a r)

/-- All coefficients are zero. -/
def Table.isZero : Table → Bool
  | nil => true
  | node l _ b r => b.all (fun a ↦ Nat.beq a.natAbs 0) && (isZero l && isZero r)

/-- All products are moved by the permutations with the numbers in the list, and their coefficients
are collected. -/
def collect (perms : List (Nat × Nat)) : Poly → List Nat → Table → Table
  | s :: p, w :: W, T =>
      collect perms p W (T.insert (maskOf (perms.getD w (0, 0)).1 s.2) s.1)
  | _, _, T => T

/-- After permutations of the places all products cancel. -/
def cancels (K : Nat) (perms : List (Nat × Nat)) (W : List Nat) (p : Poly) : Bool :=
  (perms.all (permValid K) && W.all (Nat.blt · perms.length)) &&
    (p.all (fun s ↦ s.2.all fun e ↦ isPlace K e.1 && isPlace K e.2) &&
      (Nat.beq p.length W.length &&
        (collect perms p W .nil).isZero))

/-- The goal is a sum of terms, up to permutations of the places. -/
def certifies (n : Size) (terms : List Term) (goal : Poly) (perms : List (Nat × Nat))
    (W : List Nat) : Bool :=
  terms.all (Term.valid n) &&
    cancels n.names perms W (terms.flatMap (Term.poly n) ++ Poly.smul [-1] goal)

/-- Products with coefficients that have the factor `n * (n - 1) * … * (n - m + 1)`. -/
def Poly.build (n : Size) (l : List (Nat × Coeff × List Pair)) : Poly :=
  l.map fun s ↦ (Coeff.falling n s.1 s.2.1, s.2.2)

end ClearSets.FourRows
