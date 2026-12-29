module

public import FewRows.Eight.Data.Layer

/-!
# An alternative reduction path for the exact expansion

Replay in the kernel with ordinary structural recursors in the inner loops.
The public statement `run_eq` includes failure, arbitrary shapes, nonzero
initial tables, marked labels and skipped selectors. Nothing here changes
the witness or the format. The outer loops follow PatternChecker verbatim.
The original checker and its soundness proof remain the specification.
-/

@[expose] public section

namespace FewRows.Fast
open Chunks

noncomputable section

def get (P : Table Relabel) : Nat → Relabel :=
  Table.rec (motive := fun _ => Nat → Relabel) (fun r _ => r)
    (fun _ _ l r i =>
      Bool.rec (motive := fun _ => Relabel) (r (Nat.div i 2)) (l (Nat.div i 2))
        (Nat.beq (Nat.mod i 2) 0)) P

def imageOf (map : Nat) (E : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun e _ tail a => tail (Nat.lor a (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight map e) 64)))) E

def update (W B : Nat) (R : T) : T → Nat → Nat → Nat → Option T :=
  Table.rec (motive := fun _ => T → Nat → Nat → Nat → Option T)
    (fun x a i k v =>
      Table.rec (motive := fun _ => Option T)
        (fun y =>
          let y' := Nat.add y (Nat.shiftLeft v (Nat.mul B i))
          cond (Nat.beq (Nat.mod (Nat.shiftRight x (Nat.mul 96 i)) (2 ^ 96)) k &&
            (Nat.ble (Nat.succ i) (2 ^ W) && Nat.ble (Nat.mod y' 2) 1)) (some (.leaf y')) none)
        (fun _ _ _ _ => none) a)
    (fun _ _ l r a i k v =>
      Table.rec (motive := fun _ => Option T) (fun _ => none)
        (fun x y _ _ =>
          Bool.rec (motive := fun _ => Option T)
            (Option.rec (motive := fun _ => Option T) none (fun t => some (.node x t))
              (r y (Nat.div i 2) k v))
            (Option.rec (motive := fun _ => Option T) none (fun t => some (.node t y))
              (l x (Nat.div i 2) k v))
            (Nat.beq (Nat.mod i 2) 0)) a)
    R

variable (F : Format) (relabel : Table Relabel) (R : Table Nat)

/-- Add one pattern, with coefficient `p - q`. -/
def leaf (src mark witness : Nat) (E : List Nat) (p q o : Nat) (A : Table Nat) :
    Option (Table Nat) :=
  cond (Nat.beq p q) (some A) <|
    let w := Nat.mod (Nat.shiftRight witness (Nat.mul 48 o)) 281474976710656
    let r := get relabel (Nat.div w 16777216)
    let start := r.start mark
    cond (Nat.beq r.src src)
      (update F.window (Nat.mul 2 F.bits) R A (Nat.mod w 16777216) (imageOf r.map E start)
        (Nat.add p (Nat.shiftLeft q F.bits))) none

/-- Run through all sets of conflicts of the new label in row `j`. `e` is the edge from the next
label to the new one. -/
def expand (src mark witness j mult : Nat) (ls : List Label) :
    Nat → List Nat → Nat → Nat → Nat → T → Option T :=
  List.rec (motive := fun _ => Nat → List Nat → Nat → Nat → Nat → T → Option T)
    (fun _ => leaf F relabel R src mark witness)
    (fun l _ next e E p q o A =>
      let e' := Nat.add e 48
      let no := Nat.mul 2 o
      let u := Nat.mul mult l.weight
      cond (Nat.beq l.row j) (next e' E p q o A)
        (Option.rec (motive := fun _ => Option T) none
          (next e' (e :: E) (cond l.neg p (Nat.add p u)) (cond l.neg (Nat.add q u) q)
            (Nat.succ no))
          (next e' E p q no A))) ls

/-- Add the patterns of a group that belong to the table number `s`. -/
def bases (s : Nat) (g : Group) (src : Nat) : List Base → Nat → Table Nat → Option (Table Nat)
  | [], _, A => some A
  | b :: l, j, A =>
    andThen (cond (Nat.beq b.sel s)
      (expand F relabel R (Nat.add src (Nat.mul j (Nat.pow 8 (Nat.pred F.size)))) g.mark b.witness j
        (cond (Nat.beq j g.used) (Nat.sub F.rows j) 1) g.labels (Nat.mul 6 (Nat.pred F.size))
        g.edges
        (cond b.neg 0 b.value) (cond b.neg b.value 0) 0 A) (some A)) <|
      bases s g src l (Nat.succ j)

/-- Add the patterns of all groups that belong to the table number `s`. -/
def run (s : Nat) : List Group → Table Nat → Option (Table Nat)
  | [], A => some A
  | g :: l, A => andThen (bases F relabel R s g (Format.rowsOf g.labels) g.bases 0 A) (run s l)

theorem get_eq (P : Table Relabel) (i : Nat) : get P i = P.get i := by
  induction P generalizing i with
  | leaf => rfl
  | node l r hl hr =>
    change Bool.rec (motive := fun _ => Relabel) (get r (Nat.div i 2)) (get l (Nat.div i 2))
      (Nat.beq (Nat.mod i 2) 0) = _
    rw [hl, hr, Table.get]
    cases Nat.beq (Nat.mod i 2) 0 <;> rfl

theorem image_eq (m : Nat) (E : List Nat) (a : Nat) : imageOf m E a = image m E a := by
  induction E generalizing a with
  | nil => rfl
  | cons e E ih =>
    rw [image]
    exact ih _

theorem update_eq (W B : Nat) (R A : T) (i k v : Nat) :
    update W B R A i k v = put W B R A i k v := by
  induction R generalizing A i with
  | leaf => cases A <;> rfl
  | node l r hl hr =>
    cases A with
    | leaf => rfl
    | node x y =>
      change Bool.rec (motive := fun _ => Option T)
        (Option.rec (motive := fun _ => Option T) none (fun t => some (.node x t))
          (update W B r y (Nat.div i 2) k v))
        (Option.rec (motive := fun _ => Option T) none (fun t => some (.node t y))
          (update W B l x (Nat.div i 2) k v)) (Nat.beq (Nat.mod i 2) 0) = _
      rw [hl, hr, put]
      cases Nat.beq (Nat.mod i 2) 0
      · cases put W B r y (Nat.div i 2) k v <;> rfl
      · cases put W B l x (Nat.div i 2) k v <;> rfl

theorem leaf_eq (src m w : Nat) (E : List Nat) (p q o : Nat) (A : T) :
    leaf F relabel R src m w E p q o A = F.leaf relabel R src m w E p q o A := by
  simp only [leaf, get_eq, image_eq, update_eq, Format.leaf]

theorem expand_eq (src m w j d : Nat) (ls : List Label) :
    expand F relabel R src m w j d ls = F.expand relabel R src m w j d ls := by
  induction ls with
  | nil =>
    funext e E p q o A
    exact leaf_eq _ _ _ _ _ _ _ _ _ _ _
  | cons l ls ih =>
    funext e E p q o A
    let recStep := expand F relabel R src m w j d ls
    let z := Nat.add e 48
    let u := Nat.mul d l.weight
    let b := Nat.mul 2 o
    change cond (Nat.beq l.row j) (recStep z E p q o A)
      (Option.rec (motive := fun _ => Option T) none
        (recStep z (e :: E) (cond l.neg p (Nat.add p u)) (cond l.neg (Nat.add q u) q)
          (Nat.succ b)) (recStep z E p q b A)) = _
    unfold recStep z b u
    rw [ih, Format.expand]
    cases F.expand relabel R src m w j d ls (Nat.add e 48) E p q (Nat.mul 2 o) A <;> rfl

theorem bases_eq (s : Nat) (g : Group) (src : Nat) (bs : List Base) (j : Nat) :
    bases F relabel R s g src bs j = F.bases relabel R s g src bs j := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    funext A
    simp only [bases, Format.bases, expand_eq, ih]

theorem run_eq (s : Nat) (l : List Group) :
    run F relabel R s l = F.run relabel R s l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    funext A
    simp only [run, Format.run, bases_eq, ih]

/-- Return the old equation so all load, sign, join and equality code is shared. -/
theorem result {f : Format} {p : Table Relabel} {r a b : T} {s : Nat} {l : List Group}
    (h : b.isResult (run f p r s l a) = true) : f.run p r s l a = some b := by
  rw [run_eq] at h
  exact Chunks.result h

end
end FewRows.Fast
