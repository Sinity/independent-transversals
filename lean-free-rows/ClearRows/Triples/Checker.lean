module

public import Mathlib.Data.Int.Notation

/-!
# The checker

Rows get names `0, 1, …`, at most six, and in each row there are at most five labels, which are
called copies. The copy `k` in the row with the name `r` has the place `6 * k + r`. A `Poly` is a
sum of products of conflict indicators of two places. Its coefficients are polynomials in a number
`t`, and the number of rows is `n₀ + d * t`.

This file has only definitions. The meaning is proved in `ClearRows.Triples.Soundness`.
-/

@[expose] public section

namespace ClearRows.Triples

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
def rowOf (p : Nat) : Nat := Nat.mod p 6

/-- The place of the copy `k` in the row with the name `r`. -/
def placeAt (k r : Nat) : Nat := Nat.add (Nat.mul 6 k) r

/-- The number of rows is `n₀ + d * t`, and `names` is the number of names. -/
structure Size where
  n₀ : Nat
  d : Nat
  names : Nat

/-- The number of rows minus `r`. -/
def Size.minus (n : Size) (r : Nat) : Coeff := [(n.n₀ : Int) - (r : Int), n.d]

/-- The name `r` can be used, or all rows have names below `r`. -/
def Size.room (n : Size) (r : Nat) : Bool :=
  Nat.blt r n.names || (Nat.beq r n.names && (Nat.beq n.n₀ n.names && Nat.beq n.d 0))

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
    (Nat.blt (rowOf e.1) r && Nat.blt e.1 (6 * k)) && (Nat.blt (rowOf e.2) r && Nat.blt e.2 (6 * k))

/-- The product with the number of conflicts of the label in the place `a` with the copy `k` in all
other rows, for a polynomial with the names below `r`. -/
def joins (n : Size) (r k a : Nat) (p : Poly) : Poly :=
  ((List.range' 0 r).flatMap fun b ↦
    bif Nat.beq b (rowOf a) then [] else times (a, placeAt k b) p) ++
      bif Nat.blt r n.names then smul (n.minus r) (times (a, placeAt k r) p) else []

/-- The product with `1 - 2 * m`, where `m` is the conflict mass of the label in the place `a`. The
copy `k` is new. -/
def slack (n : Size) (r k a : Nat) (p : Poly) : Poly := p ++ smul [-2] (joins n r k a p)

/-- The product with `n - c - 2 * h`, where `h` is the number of conflicts, for a polynomial with
the names below `r` and the copy `0`. -/
def lower (n : Size) (r c : Nat) (p : Poly) : Poly :=
  smul (n.minus c) p ++ smul [-1] (((List.range' 0 r).flatMap fun a ↦ joins n r 0 a p) ++
    smul (n.minus r) (joins n (r + 1) 0 r p))

end Poly

/-- Labels in some places, in the rows with the names below `rows`, have the conflicts `base` and do
not have the conflicts `none`. The probability is weighted with `1 - 2 * m` for the labels in
`slack`, where `m` is the conflict mass. -/
structure Term where
  rows : Nat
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
  | a :: l, r, k, p => withSlack n l (r + 1) (k + 1) (p.slack n r k a)

/-- The condition for the names and copies. -/
def slackValid (n : Size) : List Nat → Nat → Nat → Poly → Bool
  | [], _, _, _ => true
  | a :: l, r, k, p => (p.low r k && (n.room r && Nat.blt k 5)) &&
      ((a :: l).all (fun b ↦ Nat.blt (rowOf b) r && Nat.blt b (6 * k)) &&
        slackValid n l (r + 1) (k + 1) (p.slack n r k a))

/-- The polynomial of a term, with its coefficient. -/
def poly (n : Size) (s : Term) : Poly :=
  Poly.smul (s.coeff.map Int.ofNat) (withSlack n s.slack s.rows 3 s.pattern)

/-- The condition for a term. -/
def valid (n : Size) (s : Term) : Bool := slackValid n s.slack s.rows 3 s.pattern

end Term

/-- The digit number `p` of `x` in base `32`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 5 p)) 32

/-- Test all numbers below the first argument. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

/-- The place has a name below `K`. -/
def isPlace (K p : Nat) : Bool := Nat.blt p 30 && Nat.blt (rowOf p) K

/-- The digits of `x.1` are a permutation of the places along a permutation of the rows, and `x.2`
is its inverse. -/
def permValid (K : Nat) (x : Nat × Nat) : Bool :=
  allBelow 5 fun k ↦ allBelow K fun r ↦
    isPlace K (digit x.1 (placeAt k r)) &&
      (Nat.beq (digit x.2 (digit x.1 (placeAt k r))) (placeAt k r) &&
        Nat.beq (rowOf (digit x.1 (placeAt k r))) (rowOf (digit x.1 r)))

/-- A number for the unordered pair `p`, `q`. -/
def code (p q : Nat) : Nat :=
  bif Nat.ble p q then Nat.add (Nat.mul 30 p) q else Nat.add (Nat.mul 30 q) p

/-- The set of pairs, moved by the permutation `x`, as a number in base `2`. -/
def maskOf (x : Nat) : List Pair → Nat
  | [] => 0
  | e :: L => Nat.lor (maskOf x L) (Nat.shiftLeft 1 (code (digit x e.1) (digit x e.2)))

/-- Collected coefficients of sets of pairs. -/
abbrev Table := List (Nat × Coeff)

/-- Add a multiple of a set of pairs. -/
def Table.insert (k : Nat) (a : Coeff) : Table → Table
  | [] => [(k, a)]
  | s :: T => bif Nat.beq k s.1 then (k, a.add s.2) :: T else s :: insert k a T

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
        (collect perms p W []).all fun s ↦ s.2.all fun a ↦ Nat.beq a.natAbs 0))

/-- The goal is a sum of terms, up to permutations of the places. -/
def certifies (n : Size) (terms : List Term) (goal : Poly) (perms : List (Nat × Nat))
    (W : List Nat) : Bool :=
  terms.all (Term.valid n) &&
    cancels n.names perms W (terms.flatMap (Term.poly n) ++ Poly.smul [-1] goal)

/-! ### A bound for all conflict graphs -/

/-- A polynomial in the conflict indicators of the pairs in a list `E`. The first pair `e` belongs
to the root: `node l r` is `l + c e * r`. -/
inductive Tree where
  | zero : Tree
  | leaf : Int → Tree
  | node : Tree → Tree → Tree

namespace Tree

/-- The polynomial of a tree. The pairs in `L` are factors. -/
def poly : Tree → List Pair → List Pair → Poly
  | zero, _, _ => []
  | leaf a, _, L => [([a], L)]
  | node l _, [], L => l.poly [] L
  | node l r, e :: E, L => l.poly E L ++ r.poly E (e :: L)

/-- Add a number. -/
def addLeaf (a : Int) : Tree → Tree
  | zero => leaf a
  | leaf b => leaf (a + b)
  | node l r => node (addLeaf a l) r

/-- The sum. -/
def add : Tree → Tree → Tree
  | zero, t => t
  | leaf a, t => addLeaf a t
  | node l r, zero => node l r
  | node l r, leaf a => node (addLeaf a l) r
  | node l r, node l' r' => node (add l l') (add r r')

/-- The number of names below `K` that are not in the set `m`. -/
def untouched (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bif Nat.testBit m k then untouched m k else untouched m k + 1

/-- A constant is at most `D * (u * (u - 1) * (u - 2))`, where `u` is the number of untouched
names. -/
def leafBounded (K D m : Nat) : Tree → Bool
  | zero => true
  | leaf (.negSucc _) => true
  | leaf (.ofNat a) => Nat.ble a (D * (untouched m K * (untouched m K - 1) * (untouched m K - 2)))
  | node _ _ => false

/-- The bound for all values of the conflict indicators. The set `m` has the names in conflict. -/
def bounded (K D : Nat) : List Pair → Nat → Tree → Bool
  | [], m, t => leafBounded K D m t
  | e :: E, m, node l r => bounded K D E m l &&
      bounded K D E (Nat.lor m (Nat.lor (Nat.shiftLeft 1 e.1) (Nat.shiftLeft 1 e.2))) (l.add r)
  | e :: E, m, t => bounded K D E m t &&
      bounded K D E (Nat.lor m (Nat.lor (Nat.shiftLeft 1 e.1) (Nat.shiftLeft 1 e.2))) t

end Tree

/-- All pairs of names below `K`. -/
def namePairs (K : Nat) : List Pair :=
  (List.range' 0 K).flatMap fun b ↦ (List.range' 0 b).map fun a ↦ (a, b)

/-- The goal for at most six rows: `t` is at most `D * (u * (u - 1) * (u - 2))` for all conflict
graphs, and the mean of `t` is at least `c`, where `8 * c = D * (K * (K - 1) * (K - 2))`. -/
def smallCertifies (K D c : Nat) (terms : List Term) (t : Tree) (perms : List (Nat × Nat))
    (W : List Nat) : Bool :=
  (Nat.beq (8 * c) (D * (K * (K - 1) * (K - 2))) && (t.bounded K D (namePairs K) 0 &&
    (t.poly (namePairs K) []).low K 1)) &&
    certifies ⟨K, 0, K⟩ terms (t.poly (namePairs K) [] ++ [([-(c : Int)], [])]) perms W

/-- The goal for `n ≥ 7` rows with `h` conflicts: `c` times
`8 * ((n - 2 * h) * (n - 2 * h - 1) * (n - 2 * h - 2)) - n * (n - 1) * (n - 2)`. -/
def largeGoal (c : Nat) : Poly :=
  let n : Size := ⟨7, 1, 6⟩
  Poly.smul [8 * (c : Int)] (Poly.lower n 4 2 (Poly.lower n 2 1 (Poly.lower n 0 0 [([1], [])]))) ++
    [(Coeff.smul (-(c : Int)) ((n.minus 0).mul ((n.minus 1).mul (n.minus 2))), [])]

end ClearRows.Triples
