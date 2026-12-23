module

public import ClearSets.FourRows.Rows7.Goal

/-!
# The slopes for 7 rows, part 0

Written by `scripts/generate.py` from `certificates/rows7.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows7

set_option maxRecDepth 100000 in
/-- The slopes for 7 rows. -/
def slopes7 : List (List Int) := [
    [],
    [0],
    [0, 0],
    [0, 0, 5, -51, -230],
    [0, 5, -61, -263, -622, -1136, -1772, -2494],
    [0, 5, -77, -306, -700, -1250, -1920, -2816, -3664, -4284, -4506, -4127, -2914],
    [4, -102, -368, -800, -1389, -2319, -3351, -4296, -5306, -5406, -4678, -3138, -817, 1302,
    2026, 0, 0, 0]]

set_option maxRecDepth 100000 in
theorem slopes7_valid : slopesValid 7 (16 * factor) 3 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes7 = true := by
  decide +kernel

end ClearSets.FourRows.Rows7
