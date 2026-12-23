module

/-!
# The checker

There are `n` rows with `n` places each; the place `p < n * n` lies in row `p / n`. A `Term` is a
multiple of the mean of a product of factors `c`, `1 - c` and `1 - 2 * ∑ c`. The checker multiplies
out some of the factors and replaces every product by one from a list of representatives, using a
stored permutation of the places. The coefficients of all representatives are collected in one
number, in base `2 ^ digitBits`, first for the products with a plus sign, then for the others.

This file has only definitions, written so that the kernel evaluates them quickly. The meaning is
proved in `FewRows.Soundness`.
-/

@[expose] public section

namespace FewRows

/-- Two places `(p, q)`, for the factor `c (y p) (y q)`. -/
abbrev Pair := Nat × Nat

/-- `mult` times the mean of the product of the factors `c (y p) (y q)` for `(p, q)` in
`base`, the factors `1 - c (y p) (y q)` for `(p, q)` in `singles`, and the factors
`1 - 2 * ∑ z ∈ s.2, c (y s.1) (y z)` for `s` in `slacks`, with a minus sign if `neg`. The number
`witness` lists a permutation and a representative for every product in the expansion of the
singles and slacks. -/
structure Term where
  neg : Bool
  mult : Nat
  base : List Pair
  singles : List Pair
  slacks : List (Nat × List Nat)
  witness : Nat

/-- The factor `1 - k * ∑ e, c (y e.1) (y e.2)`. -/
abbrev Factor := Nat × List Pair

/-- The factors that the checker multiplies out. -/
def Term.factors (t : Term) : List Factor :=
  t.singles.map (fun e ↦ (1, [e])) ++ t.slacks.map fun s ↦ (2, s.2.map fun z ↦ (s.1, z))

/-- The representatives and the permutations with their inverses. A permutation of places or rows is
a number whose digits in base `64` are the values. A set of pairs is a number in base `2`. -/
structure Certificate where
  reps : Nat → Nat
  numReps : Nat
  places : Nat → Nat
  placesInv : Nat → Nat
  rows : Nat → Nat
  rowsInv : Nat → Nat
  numPerms : Nat
  digitBits : Nat

/-- The digit number `p` of `x` in base `64`. -/
def digit (x p : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 6 p)) 64

/-- The position of an unordered pair in a set of pairs. -/
def code (m p q : Nat) : Nat :=
  cond (Nat.ble p q) (Nat.add (Nat.mul m p) q) (Nat.add (Nat.mul m q) p)

/-- The set of the pairs `L` after the permutation `x`. -/
def maskOf (m x : Nat) : List Pair → Nat
  | [] => 0
  | e :: L => Nat.lor (maskOf m x L) (Nat.shiftLeft 1 (code m (digit x e.1) (digit x e.2)))

/-- The sum, if both arguments are present. -/
def add? : Option Nat → Option Nat → Option Nat
  | some a, some b => some (Nat.add a b)
  | _, _ => none

/-- The sum of `g e o` over the list, where `o` counts upwards. -/
def branches (g : Pair → Nat → Option Nat) : List Pair → Nat → Option Nat
  | [], _ => some 0
  | e :: l, o => add? (g e o) (branches g l (Nat.succ o))

namespace Certificate

variable (C : Certificate) (n : Nat)

/-- The contribution of one product: `mult` at the digit of its representative. -/
def leaf (L : List Pair) (neg : Bool) (mult w : Nat) : Option Nat :=
  let i := Nat.mod w 4096
  let j := Nat.div w 4096
  cond (Nat.ble (Nat.succ i) C.numReps && (Nat.ble (Nat.succ j) C.numPerms &&
      Nat.beq (maskOf (Nat.mul n n) (C.places j) L) (C.reps i)))
    (some (Nat.shiftLeft mult (Nat.mul C.digitBits (cond neg (Nat.add C.numReps i) i)))) none

/-- Multiply out the factors. -/
def expand (witness : Nat) : List Factor → List Pair → Bool → Nat → Nat → Option Nat
  | [], L, neg, mult, o =>
    C.leaf n L neg mult (Nat.mod (Nat.shiftRight witness (Nat.mul 24 o)) 16777216)
  | f :: F, L, neg, mult, o =>
    let o' := Nat.mul o (Nat.succ f.2.length)
    add? (expand witness F L neg mult o')
      (branches (fun e ↦ expand witness F (e :: L) (!neg) (Nat.mul mult f.1)) f.2
        (Nat.succ o'))

/-- The coefficients of all terms. -/
def total : List Term → Option Nat
  | [] => some 0
  | t :: l => add? (C.expand n t.witness t.factors t.base t.neg t.mult 0) (total l)

/-- The sum of the absolute values of all coefficients. -/
def size : List Term → Nat
  | [] => 0
  | t :: l => Nat.add (t.factors.foldr (fun f s ↦ Nat.mul s (Nat.succ (Nat.mul f.1 f.2.length)))
      t.mult) (size l)

/-- Test all numbers below the first argument. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

/-- The permutation number `j` is a permutation of the places along a permutation of the rows. -/
def permValid (j : Nat) : Bool :=
  allBelow (n * n) (fun p ↦ Nat.ble (Nat.succ (digit (C.places j) p)) (n * n) &&
    (Nat.beq (digit (C.placesInv j) (digit (C.places j) p)) p &&
      Nat.beq (Nat.div (digit (C.places j) p) n) (digit (C.rows j) (Nat.div p n)))) &&
  allBelow n fun r ↦ Nat.ble (Nat.succ (digit (C.rows j) r)) n &&
    Nat.beq (digit (C.rowsInv j) (digit (C.rows j) r)) r

/-- All places in the term exist. -/
def placesValid (t : Term) : Bool :=
  t.base.all (fun e ↦ Nat.ble (Nat.succ e.1) (n * n) && Nat.ble (Nat.succ e.2) (n * n)) &&
  t.factors.all fun f ↦ f.2.all fun e ↦
    Nat.ble (Nat.succ e.1) (n * n) && Nat.ble (Nat.succ e.2) (n * n)

/-- The slacks of a term use fresh places in different rows. -/
def slacksValid (n : Nat) (base : List Pair) (singles : List Pair) :
    List (Nat × List Nat) → Bool
  | [] => true
  | s :: S =>
    decide (s.2.map (· / n)).Nodup && (s.2.all (fun z ↦ !Nat.beq s.1 z) &&
    (s.2.all (fun z ↦ base.all (fun e ↦ !Nat.beq e.1 z && !Nat.beq e.2 z) &&
      singles.all fun e ↦ !Nat.beq e.1 z && !Nat.beq e.2 z) &&
    (S.all (fun t ↦ t.2.all (fun u ↦ !Nat.beq s.1 u) &&
      s.2.all fun z ↦ !Nat.beq z t.1 && t.2.all fun u ↦ !Nat.beq z u) &&
    slacksValid n base singles S)))

/-- The places in the slacks exist. -/
def slackPlacesValid (n : Nat) (S : List (Nat × List Nat)) : Bool :=
  S.all fun s ↦ Nat.ble (Nat.succ s.1) (n * n) && s.2.all fun z ↦ Nat.ble (Nat.succ z) (n * n)

/-- The term has a plus sign and its slacks can be used. Then it is nonnegative. -/
def termValid (n : Nat) (t : Term) : Bool :=
  !t.neg && (slackPlacesValid n t.slacks && slacksValid n t.base t.singles t.slacks)

end Certificate

/-- All pairs of rows, given by their first places. -/
def pairs (n : Nat) : List Pair :=
  (List.range n).flatMap fun s ↦ (List.range s).map fun r ↦ (n * r, n * s)

/-- Terms with the sum `D` times the mean of the product of `c` over `base` and `1 - c` over the
first list and `rest`, with a minus sign if `neg`. The factors for the first list are multiplied
out, so that the kernel can check the terms one by one. The witnesses are `w o`, `w (o + 1)`, ... -/
def splitTerms (D : Nat) (rest : List Pair) (w : Nat → Nat) :
    List Pair → List Pair → Bool → Nat → List Term
  | [], base, neg, o => [⟨neg, D, base, rest, [], w o⟩]
  | e :: l, base, neg, o => splitTerms D rest w l base neg (2 * o) ++
      splitTerms D rest w l (e :: base) (!neg) (2 * o + 1)

/-- All terms of a certificate: minus `D` times the mean of "no conflict between the first places of
the rows", with the first `k` factors multiplied out, plus `g`, plus the nonnegative terms `l`. -/
def allTerms (n D g k : Nat) (w : Nat → Nat) (w' : Nat) (l : List Term) : List Term :=
  splitTerms D ((pairs n).drop k) w ((pairs n).take k) [] true 0 ++ ⟨false, g, [], [], [], w'⟩ :: l

end FewRows
