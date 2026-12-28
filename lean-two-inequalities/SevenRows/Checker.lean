module


/-!
# The checker for exact patterns, with colored rows

Adapted from `FewRows.PatternChecker`. A pattern on `K` labels gives the row of every label and the set
of all conflicts between them. The probabilities of the patterns, summed over the permutations of the
rows that preserve the colors, are the unknowns. A `Group` is a pattern on fewer labels with a weight
at every label; `Group.run` writes the sum of the weights times "pattern and `1 / 2 - conflict mass of
the label`" as a combination of patterns with one more label, and adds the coefficients to a table. The
coefficients are correct for any `bases`, one for every row of the new label, with the right sum.

A pattern is stored as a `key`: bit `8 * i + j` says that the labels `i < j` are in conflict, the
digits in base `8` from bit `48` on are the rows, and the bits from `72` on are `x + 1` if there is
a further factor `1 / 2 - conflict mass of x`. An edge `i < j` in a list is the number
`6 * (8 * i + j)`. The colors of the rows are the digits of a number in base `8`.

All functions are written with `Nat` operations that the kernel evaluates with fast arithmetic.
-/

@[expose] public section

namespace SevenRows

/-- Test all numbers below the first argument. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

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
`rows` and `rowsInv` give the rows, `target` the new row of every label, shifted by `48` bits, and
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
of `80` bits, and as many coefficients of `B` bits. -/
def put (W B : Nat) : Table Nat → Table Nat → Nat → Nat → Nat → Option (Table Nat)
  | .leaf R, A, i, key, v =>
    match A with
    | .leaf a =>
      let a' := Nat.add a (Nat.shiftLeft v (Nat.mul B i))
      cond (Nat.beq (Nat.mod (Nat.shiftRight R (Nat.mul 80 i)) (2 ^ 80)) key &&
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
coefficients are collected in the table number `sel`. The digits of `witness` in base `2 ^ 32` give
the number of the pattern and of the renumbering, for every set of conflicts. -/
structure Base where
  sel : Nat
  neg : Bool
  value : Nat
  witness : Nat

/-- A pattern with weights at the labels and one base for every row. A further factor `1 / 2 - conflict mass of x` is given by
`mark = x + 1`, and `mark = 0` means that there is none. -/
structure Group where
  labels : List Label
  edges : List Nat
  mark : Nat
  bases : List Base

/-- The parameters: colors of the rows, number of labels after the extension, bits of a coefficient,
and `2 ^ window` keys in every leaf. -/
structure Format where
  colors : Nat
  size : Nat
  bits : Nat
  window : Nat

namespace Format

variable (F : Format) (relabel : Table Relabel) (R : Table Nat)

/-- Add one pattern, with coefficient `p - q`. -/
def leaf (src mark witness : Nat) (E : List Nat) (p q o : Nat) (A : Table Nat) :
    Option (Table Nat) :=
  cond (Nat.beq p q) (some A) <|
    let w := Nat.mod (Nat.shiftRight witness (Nat.mul 32 o)) 4294967296
    let r := relabel.get (Nat.div w 65536)
    let start := cond (Nat.beq mark 0) r.target
      (Nat.add r.target (Nat.shiftLeft (Nat.succ (octal r.labels (Nat.pred mark))) 72))
    cond (Nat.beq r.src src)
      (put F.window (Nat.mul 2 F.bits) R A (Nat.mod w 65536) (image r.map E start)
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
      (F.expand relabel R (Nat.add src (Nat.mul j (Nat.pow 8 (Nat.pred F.size)))) g.mark b.witness j 1 g.labels (Nat.mul 6 (Nat.pred F.size))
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
  0xbeeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040

/-- The weights of the labels, from label `x` on, as multiples of keys with a factor. -/
def marked (src : Nat) (E : List Nat) (t : Nat) : List Label → Nat → List Extra
  | [], _ => []
  | l :: L, x =>
    let tail := marked src E t L (Nat.succ x)
    cond (Nat.beq l.weight 0) tail <|
      ⟨0, Nat.add (Nat.mul 8 t) x, image identityMap E
        (Nat.add (Nat.shiftLeft src 48) (Nat.shiftLeft (Nat.succ x) 72)),
        cond l.neg 0 l.weight, cond l.neg l.weight 0⟩ :: tail

/-- The weights of all labels of a list of groups. -/
def markedAll : List Group → Nat → List Extra
  | [], _ => []
  | g :: l, t => marked (Format.rowsOf g.labels) g.edges t g.labels 0 ++ markedAll l (Nat.succ t)

/-! ### Conditions on the data -/

/-- The number of an edge between two labels in any order. -/
def edgeCode (a b : Nat) : Nat :=
  cond (Nat.ble a b) (Nat.add (Nat.mul 8 a) b) (Nat.add (Nat.mul 8 b) a)

/-- The renumbering is a permutation of `K` labels along a permutation of `n` rows that preserves
the colors, the digits of `col`. -/
def Relabel.valid (n K col : Nat) (r : Relabel) : Bool :=
  (Nat.beq (Nat.mod r.target (2 ^ 48)) 0 && Nat.ble (Nat.succ r.target) (2 ^ 72)) &&
  (allBelow n (fun i ↦ Nat.ble (Nat.succ (octal r.rows i)) n &&
    (Nat.beq (octal r.rowsInv (octal r.rows i)) i &&
      Nat.beq (octal col (octal r.rows i)) (octal col i))) &&
  allBelow K fun j ↦
    (Nat.ble (Nat.succ (octal r.labels j)) K && Nat.beq (octal r.labelsInv (octal r.labels j)) j) &&
    ((Nat.ble (Nat.succ (octal r.src j)) n &&
      Nat.beq (octal (Nat.shiftRight r.target 48) (octal r.labels j))
        (octal r.rows (octal r.src j))) &&
    allBelow j fun i ↦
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
  (Nat.beq g.labels.length K && Nat.beq g.bases.length n) &&
  ((g.labels.all (fun l ↦ Nat.ble (Nat.succ l.row) n) &&
    (g.bases.all (fun b ↦ Nat.ble (Nat.succ b.sel) S) && Nat.ble g.mark K)) &&
  (g.edges.all (fun e ↦ Nat.beq (Nat.mod e 6) 0 &&
      (Nat.ble (Nat.succ (Nat.div e 48)) (Nat.mod (Nat.div e 6) 8) &&
        Nat.ble (Nat.succ (Nat.mod (Nat.div e 6) 8)) K)) &&
    Nat.beq (Nat.add (positive w) (Nat.mul 2 (positive b)))
      (Nat.add (negative w) (Nat.mul 2 (negative b)))))

/-- All weights are nonnegative. -/
def Group.nonneg (g : Group) : Bool := g.labels.all fun l ↦ !l.neg

/-- No coefficient is negative. -/
def Format.nonneg (F : Format) : Table Nat → Bool :=
  Table.all fun a ↦ allBelow (2 ^ F.window) fun i ↦
    Nat.ble (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.succ (Nat.mul 2 i)))) (2 ^ F.bits))
      (Nat.mod (Nat.shiftRight a (Nat.mul F.bits (Nat.mul 2 i))) (2 ^ F.bits))

/-- The key number `i` is `key`, and its coefficient is positive. -/
def Format.positiveAt (F : Format) : Table Nat → Table Nat → Nat → Nat → Bool
  | .leaf R, A, i, key =>
    match A with
    | .leaf a =>
      Nat.beq (Nat.mod (Nat.shiftRight R (Nat.mul 80 i)) (2 ^ 80)) key &&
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

end SevenRows
