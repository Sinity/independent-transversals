module

public import ClearSets.FourRows.Rows6.Goal

/-!
# The slopes for 6 rows, part 0

Written by `scripts/generate.py` from `certificates/rows6.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows6

set_option maxRecDepth 100000 in
/-- The slopes for 6 rows. -/
def slopes6 : List (List Int) := [
    [],
    [0],
    [0, 0],
    [0, 0, 39, 0, 0],
    [0, 40, 0, 0, 0, -90, -312, -491],
    [0, 40, 17, 0, 0, -127, -385, -566, -607, -552, -206, 0, 0]]

set_option maxRecDepth 100000 in
theorem slopes6_valid : slopesValid 6 (16 * factor) 4 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes6 = true := by
  decide +kernel

end ClearSets.FourRows.Rows6
