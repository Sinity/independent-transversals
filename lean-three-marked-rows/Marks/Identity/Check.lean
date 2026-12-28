import Marks.Identity.Data

/-! # The identity on one host -/

namespace Marks.Identity

/-- The relation between two positions of a term. -/
def Tm.cls (T : Tm) (i j : ℕ) : ℕ :=
  if T.rows.getD i 0 = T.rows.getD j 0 then 0 else if (i, j) ∈ T.links then 2 else 1

/-- The number of ordered placements of a term. -/
def count (h : Host) (T : Tm) : ℕ :=
  go h.tab T.later ((List.range T.rows.length).map fun i ↦ cond (T.marks.contains i) h.free 65535)

/-- The number of choices of one port in every row without a conflict. -/
def full (h : Host) : ℕ :=
  go h.tab [[1,1,1,1,1,1,1], [1,1,1,1,1,1], [1,1,1,1,1], [1,1,1,1], [1,1,1], [1,1], [1], []]
    [3, 12, 48, 192, 768, 3072, 12288, 49152]

def total (h : Host) : List Tm → ℕ
  | [] => 0
  | T :: l => T.w * count h T + total h l

def Host.ok (h : Host) : Bool :=
  tabOK h.mate h.tab && (ports.all fun q ↦ h.free.testBit (code q) == (h.mate.getD (code q) 17 == 16)) &&
    Nat.beq (den * full h) (2 * den + total h terms)

end Marks.Identity
