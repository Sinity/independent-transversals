module

public import DegreeTwo.Cert.Defs

@[expose] public section

/-!
# The tightness test

In an equality case every outside choice is tight in a deletion certificate, and the outside
labels have uniform marginals. The test `tightOK c β` rules this out: every selection which is
tight in `c` carries more than a quarter of the total weight `β`.

The test also bounds the number of new edges: a certificate deletes `k ≤ 3` rows and adds at
most `12 - k` edges in every move, too few for a ring on the other rows if there are thirteen or
more rows.
-/

namespace DegreeTwo.Equality
open DegreeTwo.Cert

/-- The sum of `g` over the numbers below `n`. -/
def sumTo (g : Nat → Nat) (n : Nat) : Nat := ((List.range n).map g).sum

/-- Weight of the selection `S`. -/
def wt (β : List Nat) (S : Nat) : Nat :=
  sumTo (fun i => if S.testBit i then β.getD i 0 else 0) β.length

/-- The total of the weights `β`. -/
def tot (β : List Nat) : Nat := sumTo (fun i => β.getD i 0) β.length

/-- `S` is heavy, forbidden, or has slack. -/
def tightAt (k W : Nat) (forb : List (Nat × Nat)) (opts : List Nat) (mm : List (Nat × List Nat))
    (β : List Nat) (t S : Nat) : Bool :=
  Nat.blt t (4 * wt β S) || (forbHit forb S || Nat.blt (2^k * survW mm S) (countC opts S * W))

/-- The entry `c` deletes `k ≤ 3` rows, its moves add at most `12 - k` edges, and every selection is
heavy for `β`, forbidden, or has slack. -/
def tightOK (c : Entry) (β : List Nat) : Bool :=
  Nat.ble c.B.k 3 && c.mv.all (fun m => Nat.ble (c.B.k + m.2.length) 12) &&
    β.length == c.B.D.length &&
    allBelow (tightAt c.B.k c.W c.B.forb c.opts c.mm β (tot β)) c.B.D.length 0

/-- Some list of weights passes `tightOK`. -/
def Tightened (c : Entry) : Prop := ∃ β, tightOK c β = true

/-- Tests for a list of entries, with one list of weights per entry. -/
def tightAll : List Entry → List (List Nat) → Bool
  | [], _ => true
  | c :: cs, β :: βs => tightOK c β && tightAll cs βs
  | _ :: _, [] => false

theorem tightAll_mem : ∀ {cs : List Entry} {βs : List (List Nat)}, tightAll cs βs = true →
    ∀ c ∈ cs, Tightened c
  | [], _, _, c, hc => by cases hc
  | a :: cs, [], h, c, hc => by simp [tightAll] at h
  | a :: cs, β :: βs, h, c, hc => by
    simp only [tightAll, Bool.and_eq_true] at h
    cases hc with
    | head => exact ⟨β, h.1⟩
    | tail _ hm => exact tightAll_mem h.2 c hm

end DegreeTwo.Equality
