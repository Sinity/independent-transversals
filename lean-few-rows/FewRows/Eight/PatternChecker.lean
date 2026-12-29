module

public import FewRows.Checker

/-!
# The checker for exact patterns

A pattern on `K` labels gives the row of every label and the set of all conflicts between them. The
probabilities of the patterns on `n` labels are the unknowns. A `Group` is a pattern on fewer labels
with a weight at every label; `Group.run` writes the sum of the weights times
"pattern and `1 / 2 - conflict mass of the label`" as a combination of patterns with one more
label, and adds the coefficients to a table. The coefficients are correct for any `bases` with the
right sum, because the row of the new label may be chosen freely if there is no factor.

A pattern is stored as a `key`: bit `8 * i + j` says that the labels `i < j` are in conflict, the
digits in base `8` from bit `56` on are the rows, and the bits from `80` on hold up to two octal
digits. Each nonzero digit `x + 1` contributes a factor `1 / 2 - conflict mass of x`.
Pairs are sorted, smaller digit first (low). Equal digits give a square. An edge `i < j` in a list is the number
`6 * (8 * i + j)`.

This file has only definitions, written so that the kernel evaluates them quickly. The meaning is
proved in `FewRows.Eight.PatternSoundness`.
-/

@[expose] public section

namespace FewRows

/-- A binary tree with values at the leaves. -/
inductive Table (α : Type) where
  | leaf (a : α)
  | node (l r : Table α)

/-- The value at the end of the path given by the binary digits of `i`. -/
def Table.get {α : Type} : Table α → Nat → α
  | .leaf a, _ => a
  | .node l r, i => cond (Nat.beq (Nat.mod i 2) 0) (l.get (Nat.div i 2)) (r.get (Nat.div i 2))

/-- Test all values. -/
def Table.all {α : Type} (p : α → Bool) : Table α → Bool
  | .leaf a => p a
  | .node l r => l.all p && r.all p

/-- A renumbering of the labels: label `i` in row `digit src i` becomes label `digit labels i`.
`rows` and `rowsInv` give the rows, `target` the new row of every label, shifted by `56` bits, and
`map` the new edge for every edge, in base `64`. -/
structure Relabel where
  src : Nat
  target : Nat
  map : Nat
  labels : Nat
  labelsInv : Nat
  rows : Nat
  rowsInv : Nat

/-- The digit number `i` in base `8`. -/
def octal (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 3 i)) 8

/-- The key with the edges `E` after renumbering, starting from `acc`. -/
def image (map : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | e :: E, acc =>
    image map E (Nat.lor acc (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight map e) 64)))

/-- Continue with a value that is present. -/
def andThen {α : Type} (o : Option α) (f : α → Option α) : Option α :=
  match o with
  | none => none
  | some a => f a

/-- Add `v` to the coefficient number `i`, if `key` is the key number `i`. A leaf holds `2 ^ W` keys
of `96` bits, and as many coefficients of `B` bits. -/
def put (W B : Nat) : Table Nat → Table Nat → Nat → Nat → Nat → Option (Table Nat)
  | .leaf R, A, i, key, v =>
    match A with
    | .leaf a =>
      let a' := Nat.add a (Nat.shiftLeft v (Nat.mul B i))
      cond (Nat.beq (Nat.mod (Nat.shiftRight R (Nat.mul 96 i)) (2 ^ 96)) key &&
        (Nat.ble (Nat.succ i) (2 ^ W) && Nat.ble (Nat.mod a' 2) 1)) (some (.leaf a')) none
    | .node _ _ => none
  | .node R₀ R₁, A, i, key, v =>
    match A with
    | .leaf _ => none
    | .node A₀ A₁ =>
      cond (Nat.beq (Nat.mod i 2) 0)
        (match put W B R₀ A₀ (Nat.div i 2) key v with
          | none => none
          | some A' => some (.node A' A₁))
        (match put W B R₁ A₁ (Nat.div i 2) key v with
          | none => none
          | some A' => some (.node A₀ A'))

/-- A label of a pattern: its row, and its weight with a minus sign if `neg`. -/
structure Label where
  row : Nat
  neg : Bool
  weight : Nat

/-- The coefficient without conflicts of the new label, for one row of the new label. The
coefficients are collected in the table number `sel`. The digits of `witness` in base `2 ^ 48` give
the number of the pattern and of the renumbering, for every set of conflicts. -/
structure Base where
  sel : Nat
  neg : Bool
  value : Nat
  witness : Nat

/-- A pattern whose rows are the numbers below `used`, with weights and bases. The last base stands
for all rows from `used` on. The field `mark` encodes the retained factors.
A label weight consumes one more factor, possibly at an already marked slot. -/
structure Group where
  labels : List Label
  edges : List Nat
  used : Nat
  mark : Nat
  bases : List Base

/-- The parameters: number of rows, number of labels after the extension, bits of a coefficient,
and `2 ^ window` keys in every leaf. -/
structure Format where
  rows : Nat
  size : Nat
  bits : Nat
  window : Nat

/-- Put one or two one-based indices in canonical order, with zero for an absent second. -/
def packMarks (a b : Nat) : Nat :=
  cond (Nat.beq b 0 || Nat.ble a b) (Nat.add a (Nat.mul 8 b)) (Nat.add b (Nat.mul 8 a))

/-- The transported index of a retained factor, keeping absent digits absent. -/
def Relabel.digit (r : Relabel) (d : Nat) : Nat :=
  cond (Nat.beq d 0) 0 (Nat.succ (octal r.labels (Nat.pred d)))

/-- Transport the two mark slots in their original order, including multiplicity. -/
def Relabel.transport (r : Relabel) (mark : Nat) : Nat × Nat :=
  (r.digit (Nat.mod mark 8), r.digit (Nat.div mark 8))

/-- Initial arithmetic key. Sort only here, after the ordered transport. -/
def Relabel.start (r : Relabel) (mark : Nat) : Nat :=
  cond (Nat.beq mark 0) r.target
    (let ds := r.transport mark
     Nat.add r.target (Nat.shiftLeft (packMarks ds.1 ds.2) 80))

/-- Retained factors on the old slots with total cost at most eight after extension.
The unmarked case requires no constraint here, since the format bounds the size. -/
def validMark (K mark : Nat) : Bool :=
  Nat.beq mark 0 || (Nat.ble K 6 && Nat.ble 1 (Nat.mod mark 8) &&
    Nat.ble (Nat.mod mark 8) K && Nat.ble (Nat.div mark 8) K &&
    (Nat.ble K 5 || Nat.beq (Nat.div mark 8) 0))

namespace Format

variable (F : Format) (relabel : Table Relabel) (R : Table Nat)

/-- Add one pattern, with coefficient `p - q`. -/
def leaf (src mark witness : Nat) (E : List Nat) (p q o : Nat) (A : Table Nat) :
    Option (Table Nat) :=
  cond (Nat.beq p q) (some A) <|
    let w := Nat.mod (Nat.shiftRight witness (Nat.mul 48 o)) 281474976710656
    let r := relabel.get (Nat.div w 16777216)
    let start := r.start mark
    cond (Nat.beq r.src src)
      (put F.window (Nat.mul 2 F.bits) R A (Nat.mod w 16777216) (image r.map E start)
        (Nat.add p (Nat.shiftLeft q F.bits))) none

/-- Run through all sets of conflicts of the new label in row `j`. `e` is the edge from the next
label to the new one. -/
def expand (src mark witness j mult : Nat) :
    List Label → Nat → List Nat → Nat → Nat → Nat → Table Nat → Option (Table Nat)
  | [], _, E, p, q, o, A => F.leaf relabel R src mark witness E p q o A
  | l :: L, e, E, p, q, o, A =>
    cond (Nat.beq l.row j) (expand src mark witness j mult L (Nat.add e 48) E p q o A) <|
      andThen (expand src mark witness j mult L (Nat.add e 48) E p q (Nat.mul 2 o) A) <|
        expand src mark witness j mult L (Nat.add e 48) (e :: E)
          (cond l.neg p (Nat.add p (Nat.mul mult l.weight)))
          (cond l.neg (Nat.add q (Nat.mul mult l.weight)) q) (Nat.succ (Nat.mul 2 o))

/-- The rows of the labels as a number in base `8`. -/
def rowsOf : List Label → Nat
  | [] => 0
  | l :: L => Nat.add l.row (Nat.mul 8 (rowsOf L))

/-- Add the patterns of a group that belong to the table number `s`. -/
def bases (s : Nat) (g : Group) (src : Nat) : List Base → Nat → Table Nat → Option (Table Nat)
  | [], _, A => some A
  | b :: l, j, A =>
    andThen (cond (Nat.beq b.sel s)
      (F.expand relabel R (Nat.add src (Nat.mul j (Nat.pow 8 (Nat.pred F.size)))) g.mark b.witness j
        (cond (Nat.beq j g.used) (Nat.sub F.rows j) 1) g.labels (Nat.mul 6 (Nat.pred F.size))
        g.edges
        (cond b.neg 0 b.value) (cond b.neg b.value 0) 0 A) (some A)) <|
      bases s g src l (Nat.succ j)

/-- Add the patterns of all groups that belong to the table number `s`. -/
def run (s : Nat) : List Group → Table Nat → Option (Table Nat)
  | [], A => some A
  | g :: l, A => andThen (F.bases relabel R s g (rowsOf g.labels) g.bases 0 A) (run s l)

end Format

/-- A multiple `p - q` of the key number `index` of the table number `sel`. -/
structure Extra where
  sel : Nat
  index : Nat
  key : Nat
  p : Nat
  q : Nat

/-- Add the multiples that belong to the table number `s`. -/
def Format.addKeys (F : Format) (R : Table Nat) (s : Nat) :
    List Extra → Table Nat → Option (Table Nat)
  | [], A => some A
  | e :: l, A =>
    andThen (cond (Nat.beq e.sel s)
      (put F.window (Nat.mul 2 F.bits) R A e.index e.key (Nat.add e.p (Nat.shiftLeft e.q F.bits)))
      (some A)) (addKeys F R s l)

/-- The map of edges for the identity: the digit number `c` is `c`. -/
def identityMap : Nat :=
  0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040

/-- The weights of the labels, from label `x` on, as multiples of keys with factors.
Used only with zero or one previously retained factor. -/
def marked (src : Nat) (E : List Nat) (t mark : Nat) : List Label → Nat → List Extra
  | [], _ => []
  | l :: L, x =>
    let tail := marked src E t mark L (Nat.succ x)
    cond (Nat.beq l.weight 0) tail <|
      ⟨0, Nat.add (Nat.mul 8 t) x, image identityMap E
        (Nat.add (Nat.shiftLeft src 56) (Nat.shiftLeft (packMarks (Nat.succ x) mark) 80)),
        cond l.neg 0 l.weight, cond l.neg l.weight 0⟩ :: tail

/-- The weights of all labels of a list of groups. -/
def markedAll : List Group → Nat → List Extra
  | [], _ => []
  | g :: l, t => marked (Format.rowsOf g.labels) g.edges t g.mark g.labels 0 ++ markedAll l (Nat.succ t)

/-! ### Conditions on the data -/

/-- The number of an edge between two labels in any order. -/
def edgeCode (a b : Nat) : Nat :=
  cond (Nat.ble a b) (Nat.add (Nat.mul 8 a) b) (Nat.add (Nat.mul 8 b) a)

/-- The renumbering is a permutation of `K` labels along a permutation of `n` rows. -/
def Relabel.valid (n K : Nat) (r : Relabel) : Bool :=
  (Nat.beq (Nat.mod r.target (2 ^ 56)) 0 && Nat.ble (Nat.succ r.target) (2 ^ 80)) &&
  (Certificate.allBelow n (fun i ↦ Nat.ble (Nat.succ (octal r.rows i)) n &&
    Nat.beq (octal r.rowsInv (octal r.rows i)) i) &&
  Certificate.allBelow K fun j ↦
    (Nat.ble (Nat.succ (octal r.labels j)) K && Nat.beq (octal r.labelsInv (octal r.labels j)) j) &&
    ((Nat.ble (Nat.succ (octal r.src j)) n &&
      Nat.beq (octal (Nat.shiftRight r.target 56) (octal r.labels j))
        (octal r.rows (octal r.src j))) &&
    Certificate.allBelow j fun i ↦
      Nat.beq (Nat.mod (Nat.shiftRight r.map (Nat.mul 6 (Nat.add (Nat.mul 8 i) j))) 64)
        (edgeCode (octal r.labels i) (octal r.labels j))))

/-- The sum of the numbers with a minus sign if the first component is true: positive part. -/
def positive : List (Bool × Nat) → Nat
  | [] => 0
  | a :: l => Nat.add (cond a.1 0 a.2) (positive l)

/-- The negative part. -/
def negative : List (Bool × Nat) → Nat
  | [] => 0
  | a :: l => Nat.add (cond a.1 a.2 0) (negative l)

/-- A group with `K` labels in rows below `n` and tables below `S`. The sum of the weights and twice
the bases is zero. -/
def Group.valid (n K S : Nat) (g : Group) : Bool :=
  let w := g.labels.map fun l ↦ (l.neg, l.weight)
  let b := g.bases.map fun b ↦ (b.neg, b.value)
  (Nat.beq g.labels.length K && (Nat.beq g.bases.length (Nat.succ g.used) &&
    Nat.ble (Nat.succ g.used) n)) &&
  ((g.labels.all (fun l ↦ Nat.ble (Nat.succ l.row) g.used) &&
    (g.bases.all (fun b ↦ Nat.ble (Nat.succ b.sel) S) && validMark K g.mark)) &&
  (g.edges.all (fun e ↦ Nat.beq (Nat.mod e 6) 0 &&
      (Nat.ble (Nat.succ (Nat.div e 48)) (Nat.mod (Nat.div e 6) 8) &&
        Nat.ble (Nat.succ (Nat.mod (Nat.div e 6) 8)) K)) &&
    Nat.beq (Nat.add (positive w) (Nat.mul 2 (positive b)))
      (Nat.add (negative w) (Nat.mul 2 (negative b)))))

/-- All weights are nonnegative. -/
def Group.nonneg (g : Group) : Bool := g.labels.all fun l ↦ !l.neg

/-- No coefficient is negative. -/
def Format.nonneg (F : Format) : Table Nat → Bool :=
  Table.all fun a ↦ Certificate.allBelow (2 ^ F.window) fun i ↦
    Nat.ble (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.succ (Nat.mul 2 i)))) (2 ^ F.bits))
      (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.mul 2 i))) (2 ^ F.bits))

/-- The key number `i` is `key`, and its coefficient is positive. -/
def Format.positiveAt (F : Format) : Table Nat → Table Nat → Nat → Nat → Bool
  | .leaf R, A, i, key =>
    match A with
    | .leaf a =>
      Nat.beq (Nat.mod (Nat.shiftRight R (Nat.mul 96 i)) (2 ^ 96)) key &&
        (Nat.ble (Nat.succ i) (2 ^ F.window) &&
        Nat.ble (Nat.succ (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.succ (Nat.mul 2 i))))
          (2 ^ F.bits))) (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.mul 2 i))) (2 ^ F.bits)))
    | .node _ _ => false
  | .node R₀ R₁, A, i, key =>
    match A with
    | .leaf _ => false
    | .node A₀ A₁ =>
      cond (Nat.beq (Nat.mod i 2) 0) (F.positiveAt R₀ A₀ (Nat.div i 2) key)
        (F.positiveAt R₁ A₁ (Nat.div i 2) key)

/-- Equality of tables. -/
def Table.eqb : Table Nat → Table Nat → Bool
  | .leaf a, t => match t with
    | .leaf b => Nat.beq a b
    | .node _ _ => false
  | .node l r, t => match t with
    | .leaf _ => false
    | .node l' r' => l.eqb l' && r.eqb r'

/-- The computation succeeds and gives the table `T`. -/
def Table.isResult (T : Table Nat) : Option (Table Nat) → Bool
  | none => false
  | some t => t.eqb T

/-! ### Arithmetic checks for the three layers

The data can be compiled with just this module. The soundness proof relates these
integer checks to the means of patterns in arbitrary weighted conflict graphs.
-/

/-- A table of zeros of the same form. -/
def Table.zero : Table Nat → Table Nat
  | .leaf _ => .leaf 0
  | .node l r => .node l.zero r.zero

/-- The sum of the absolute weights. -/
def weightSum (L : List Label) : Nat := L.foldr (fun l s ↦ s + l.weight) 0

/-- The conditions on the format and the renumberings. -/
structure Format.Good (F : Format) (n K : Nat) (relabel : Table Relabel) : Prop where
  rows : F.rows = n
  size : F.size = K + 1
  le : K + 1 ≤ 8
  rows_le : n ≤ 8
  valid : relabel.all (Relabel.valid n (K + 1)) = true

/-- A bound for the sum of all coefficients of a group. -/
def Group.load (n : Nat) (g : Group) : List Base → Nat
  | [] => 0
  | b :: l => 2 ^ g.labels.length * (b.value + n * weightSum g.labels) + g.load n l

/-- A bound for the sum of all coefficients. -/
def loads (n : Nat) (l : List Group) : Nat := (l.map fun g ↦ g.load n g.bases).sum

/-- A bound for the sum of the coefficients. -/
def extraLoad (l : List Extra) : Nat := (l.map fun e ↦ e.p + e.q).sum

/-- All labels lie in different rows, in their order, without conflicts and without a factor. -/
structure IsFreeKey (n key : Nat) : Prop where
  rows : ∀ i < n, octal (key >>> 56) i = i
  low : key % 2 ^ 56 = 0
  high : key >>> 80 = 0

/-- A trace from one table to another. Its two lists specify the exact inputs used. -/
inductive PatternSteps (F : Format) (n K s : Nat) (R : Table Nat) :
    Table Nat → Table Nat → List Extra → List Group → Prop where
  | keys {A T e} (run : T.isResult (F.addKeys R s e A) = true) :
      PatternSteps F n K s R A T e []
  | groups {A T l r} (good : F.Good n K r) (run : T.isResult (F.run r R s l A) = true) :
      PatternSteps F n K s R A T [] l
  | append {A B T e e' l l'} (left : PatternSteps F n K s R A B e l)
      (right : PatternSteps F n K s R B T e' l') :
      PatternSteps F n K s R A T (e ++ e') (l ++ l')

/-- Join an equality for the seed and an equality for the expansion.
This also accepts results assembled by pointwise addition of independent chunks. -/
theorem PatternSteps.of_runs {F : Format} {n K s : Nat} {R A B T : Table Nat}
    {e : List Extra} {l : List Group} {r : Table Relabel}
    (good : F.Good n K r) (seed : F.addKeys R s e A = some B)
    (run : F.run r R s l B = some T) : PatternSteps F n K s R A T e l := by
  have self (t : Table Nat) : t.isResult (some t) = true := by
    change t.eqb t = true
    induction t with
    | leaf a => exact Nat.beq_refl _
    | node _ _ ih ih' => exact Bool.and_eq_true_iff.mpr ⟨ih, ih'⟩
  have h := PatternSteps.append (PatternSteps.keys (F := F) (R := R) (s := s)
    (e := e) (A := A) (T := B) (by rw [seed]; exact self B))
    (PatternSteps.groups good (l := l) (T := T) (by rw [run]; exact self T))
  simpa only [List.append_nil, List.nil_append] using h

/-- One selector of a layer. No graph, probability or real inequality occurs in this input. -/
structure CheckedPiece (n K s : Nat) (e : List Extra) (l : List Group) where
  format : Format
  keys : Table Nat
  result : Table Nat
  steps : PatternSteps format n K s keys keys.zero result e l
  capacity : extraLoad e + loads n l < 2 ^ format.bits
  nonneg : format.nonneg result = true

def CheckedPiece.PositiveAt {n K s : Nat} {e : List Extra} {l : List Group}
    (p : CheckedPiece n K s e l) (i key : Nat) : Prop := p.format.positiveAt p.keys p.result i key = true

/-- Arithmetic input for the eight-row theorem. Five-slot weights are nonnegative.
The six- and seven-slot totals can have either sign. At both levels only the
special list is charged to its predecessor. Ordinary groups are added before
expansion and allow individual vanishing tests in the equality case at the top. -/
structure ThreeLayers where
  D : Nat
  g : Nat
  free : Nat
  sFree : Nat
  iFree : Nat
  sOne : Nat
  iOne : Nat
  S5 : Nat
  S6 : Nat
  S7 : Nat
  five : List Group
  six : List Group
  sixOrd : List Group
  seven : List Group
  ordinary : List Group
  freeKey : IsFreeKey 8 free
  pos : 0 < D
  ratio : g * 2 ^ 8 = 2 * D
  pos5 : 0 < S5
  pos6 : 0 < S6
  free_lt : sFree < S7
  one_lt : sOne < S7
  valid5 : five.all (Group.valid 8 5 S5) = true
  valid6 : six.all (Group.valid 8 6 S6) = true
  valid6Ord : sixOrd.all (Group.valid 8 6 S6) = true
  nonneg6Ord : sixOrd.all Group.nonneg = true
  valid7 : seven.all (Group.valid 8 7 S7) = true
  validOrd : ordinary.all (Group.valid 8 7 S7) = true
  nonneg5 : five.all Group.nonneg = true
  nonnegOrd : ordinary.all Group.nonneg = true
  first : ∀ s, s < S5 → CheckedPiece 8 5 s (markedAll six 0) five
  second : ∀ s, s < S6 → CheckedPiece 8 6 s (markedAll seven 0) (six ++ sixOrd)
  top : ∀ s, s < S7 → CheckedPiece 8 7 s
    [⟨sFree, iFree, free, D, 0⟩, ⟨sOne, iOne, 0, 0, g⟩] (seven ++ ordinary)

end FewRows
