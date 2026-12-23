module

public import ClearSets.FourRows.Rows5.Goal

/-!
# The slopes for 5 rows, part 0

Written by `scripts/generate.py` from `certificates/rows5.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows5

set_option maxRecDepth 100000 in
/-- The slopes for 5 rows. -/
def slopes5 : List (List Int) := [
    [],
    [0],
    [0, 0],
    [0, 0, 6, 0, 0],
    [0, 6, 0, 0, 0, 0, 2, 0]]

set_option maxRecDepth 100000 in
theorem slopes5_valid : slopesValid 5 (16 * factor) 1 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes5 = true := by
  decide +kernel

end ClearSets.FourRows.Rows5
