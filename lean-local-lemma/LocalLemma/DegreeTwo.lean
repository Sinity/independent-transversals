module

public import LocalLemma.Corollaries
public import DegreeTwo.Theorems

@[expose] public section

/-!
# Lists of four colours and rainbow matchings in paths and cycles

The bound `2 ^ (n + 1)` for rows of four labels and maximum degree two, `DegreeTwo.catalogue`,
applied to list colourings and rainbow matchings.
-/

namespace LocalLemma
open Finset
open scoped Classical

/-- **List colourings from lists of four.** At least `2 ^ (n + 1)`. -/
theorem listColourings_four {V : Type*} [Fintype V] [Nonempty V] {C : Type*}
    (H : SimpleGraph V) (L : V → Finset C) (hL : ∀ v, 4 ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ 2) :
    2 ^ (Fintype.card V + 1) ≤ #(listColourings H L) := by
  rw [pow_succ']
  exact Nat.cast_le (α := ℝ).mp (listColourings_of_bound H L
    (fun G hG _ => Nat.cast_le.mpr (DegreeTwo.catalogue _ Fintype.card_pos G hG)) hL hd)

/-- **Rainbow matchings in paths and cycles.** If every vertex is on at most two edges and every
colour has at least four edges, there are at least `2 ^ (n + 1)`. -/
theorem rainbowMatchings_two {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    (ends : W → Sym2 V) (colour : W → ι)
    (hD : ∀ v, #{e | v ∈ ends e} ≤ 2) (hc : ∀ i, 4 ≤ #{e | colour e = i}) :
    2 ^ (Fintype.card ι + 1) ≤ #(rainbowMatchings ends colour) := by
  rw [pow_succ']
  exact Nat.cast_le (α := ℝ).mp (rainbowMatchings_of_bound ends colour (D := 2)
    (fun G hG => Nat.cast_le.mpr (DegreeTwo.catalogue _ Fintype.card_pos G hG)) hD hc)

end LocalLemma
