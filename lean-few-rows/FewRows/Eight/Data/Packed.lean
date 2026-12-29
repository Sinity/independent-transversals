module

public import FewRows.Eight.Data.Fast

/-!
Pack small blocks of candidate increments. Decoding need not be trusted:
Fast.result checks the resulting tree against all computed leaves.
-/

@[expose] public section

namespace FewRows.Fast
open Chunks

/-- Each word holds a leaf position and two unsigned digits, with high
zeros suppressed uniformly for this block. Restore the original stride. -/
def lanes (W B U V : Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | n+1, z, a =>
    let p := Nat.mod (Nat.shiftRight z W) (2 ^ U)
    let q := Nat.mod (Nat.shiftRight z (Nat.add W U)) (2 ^ V)
    let i := Nat.mod z (2 ^ W)
    let v := Nat.add p (Nat.shiftLeft q B)
    lanes W B U V n (Nat.shiftRight z (Nat.add W (Nat.add U V)))
      (Nat.lor a (Nat.shiftLeft v (Nat.mul (Nat.mul 2 B) i)))

/-- The j-th pair of 16-bit digits is the length and starting word of
leaf j in left-to-right order within this subtree. -/
def block (W B U V index payload : Nat) : Nat → Nat → T
  | 0, j =>
    let item := Nat.shiftRight index (Nat.mul j 32)
    let count := Nat.mod item 65536
    let start := Nat.mod (Nat.shiftRight item 16) 65536
    .leaf (lanes W B U V count
      (Nat.shiftRight payload (Nat.mul start (Nat.add W (Nat.add U V)))) 0)
  | d+1, j =>
    .node (block W B U V index payload d (Nat.mul 2 j))
      (block W B U V index payload d (Nat.succ (Nat.mul 2 j)))

end FewRows.Fast
