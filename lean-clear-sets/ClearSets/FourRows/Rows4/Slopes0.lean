module

public import ClearSets.FourRows.Rows4.Goal

/-!
# The slopes for 4 rows, part 0

Written by `scripts/generate.py` from `certificates/rows4.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows4

set_option maxRecDepth 100000 in
/-- The slopes for 4 rows. -/
def slopes4 : List (List Int) := [
    [],
    [0],
    [0, -10],
    [0, -14, -98, -289, -649]]

set_option maxRecDepth 100000 in
theorem slopes4_valid : slopesValid 4 (16 * factor) 2 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes4 = true := by
  decide +kernel

end ClearSets.FourRows.Rows4
