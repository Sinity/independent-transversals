import Marks.Identity.Data

/-!
# Every host has one of the 75 types

A search builds the host from its conflicts. The state is the number `m` of rows seen so far and the list
`M` of the known mates of ports (`16`: no mate, `17`: unknown). A new row can be taken as row `m`, and the
port that is met can be taken with either value, after a renaming of the rows not seen so far.
-/

namespace Marks.Identity

/-! ### The program -/

/-- The next port to look at. -/
def next (m : ℕ) (M : List ℕ) : ℕ :=
  match (List.range m).find? fun i ↦ M.getD (2 * i + 1) 17 == 17 with
  | some i => 2 * i + 1
  | none => match (List.range m).find? fun i ↦ M.getD (2 * i) 17 == 17 with
    | some i => 2 * i
    | none => 16

/-- The rows after `r` in its path or ring. -/
def chain (M : List ℕ) (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => r :: (let v := M.getD (2 * r + 1) 16
    if v = 16 ∨ v / 2 = s then [] else chain M s n (v / 2))

def insert (a : ℕ × List ℕ) : List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [] => [a]
  | b :: l => if a.1 ≤ b.1 then a :: b :: l else b :: insert a l

/-- The rows in the order of the type: rings, then paths, by length. -/
def order (M : List ℕ) : List ℕ :=
  ((List.range 8).foldr (fun r l ↦
    let c := chain M r 8 r
    if M.getD (2 * r) 17 = 16 then insert (100 + c.length, c) l
    else if c.all (r ≤ ·) && M.getD (2 * c.getLastD 0 + 1) 16 == 2 * r then insert (c.length, c) l
    else l) []).flatMap (·.2)

def inverse (o : List ℕ) : List ℕ := (List.range 8).map fun r ↦ o.idxOf r

/-- The mates after the renaming `o` of the rows. -/
def rename (o o' M : List ℕ) : List ℕ := (List.range 16).map fun p ↦
  let v := M.getD (2 * o.getD (p / 2) 0 + p % 2) 17
  if v < 16 then 2 * o'.getD (v / 2) 0 + v % 2 else v

def leaf (types : List (List ℕ)) (M : List ℕ) : Bool :=
  let o := order M
  let o' := inverse o
  ((List.range 8).all fun i ↦ Nat.blt (o.getD i 8) 8 && Nat.blt (o'.getD i 8) 8 &&
    Nat.beq (o'.getD (o.getD i 8) 8) i && Nat.beq (o.getD (o'.getD i 8) 8) i) &&
  types.contains (rename o o' M)

/-- `f n`, where `n` is evaluated first. -/
def forceB (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

/-- `f M`, where the entries of `M` are evaluated first. -/
def eval : List ℕ → (List ℕ → Bool) → Bool
  | [], f => f []
  | a :: l, f => forceB a fun a ↦ eval l fun l ↦ f (a :: l)

/-- All ports of the rows from `u` on have a mate. -/
def search (types : List (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | n + 1, u, m, M => eval M fun M ↦ forceB (next m M) fun q ↦
    if q < 2 * m then
      (Nat.ble u (q / 2) || search types n u m (M.set q 16)) &&
      ((List.range (2 * m)).all fun q' ↦ Nat.beq (q' / 2) (q / 2) ||
        if M.getD q' 17 = 17 then search types n u m ((M.set q q').set q' q)
        else !Nat.beq (M.getD q' 17) q) &&
      (Nat.ble 8 m || search types n u (m + 1)
        ((M.set q (2 * m + (1 - q % 2))).set (2 * m + (1 - q % 2)) q))
    else if m < 8 then
      if u < 8 then search types n u (m + 1) M
      else search types n u (m + 1) (M.set (2 * m) 16) && search types n m m M
    else leaf types M

def allTypes : List (List ℕ) := hosts.map (·.mate)

end Marks.Identity
