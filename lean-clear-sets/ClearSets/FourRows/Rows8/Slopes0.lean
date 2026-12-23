module

public import ClearSets.FourRows.Rows8.Goal

/-!
# The slopes for 8 rows, part 0

Written by `scripts/generate.py` from `certificates/rows8.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows8

set_option maxRecDepth 100000 in
/-- The slopes for 8 rows. -/
def slopes8 : List (List Int) := [
    [],
    [0],
    [0, 0],
    [0, 0, 0, 0, -27],
    [0, 0, -4, -34, -101, -206, -342, -488],
    [0, 0, -5, -40, -113, -227, -370, -523, -657, -777, -763, -548, -100],
    [0, -7, -47, -130, -252, -404, -563, -740, -871, -848, -667, -148, 0, 743, 2573, 4220, 2258, 0],
    [0, -10, -59, -151, -284, -444, -612, -878, -1011, -1253, -962, -245, 109, 1116, 2780, 4967,
    7950, 11183, 14188, 15947, 14225, 3513, 0, 0, 0]]

set_option maxRecDepth 100000 in
theorem slopes8_valid : slopesValid 8 (16 * factor) 1 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes8 = true := by
  decide +kernel

end ClearSets.FourRows.Rows8
