module

public import ClearSets.FourRows.Rows9.Goal

/-!
# The slopes for 9 rows, part 0

Written by `scripts/generate.py` from `certificates/rows9.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.Rows9

set_option maxRecDepth 100000 in
/-- The slopes for 9 rows. -/
def slopes9 : List (List Int) := [
    [],
    [0],
    [0, 0],
    [0, 0, 0, 0, -135],
    [0, 0, -12, -195, -691, -1671, -3313, -5800],
    [0, 0, -33, -240, -787, -1846, -3595, -6219, -9908, -14857, -21270, -29895, -40748],
    [0, -44, -288, -899, -2051, -3922, -6697, -10568, -15731, -22765, -32172, -43651, -57435,
    -73758, -92862, -114989, -140392, -170638],
    [0, -66, -360, -1049, -2307, -4314, -7256, -11323, -16939, -25144, -35208, -47384, -61915,
    -79040, -99273, -124107, -152332, -184252, -220160, -260348, -305105, -354727, -409511,
    -469759, -536089],
    [-132, -479, -1258, -2636, -4793, -7915, -12444, -19837, -28711, -39459, -53717, -71693,
    -91655, -114426, -143827, -173988, -208154, -246603, -289619, -337491, -390516, -448995,
    -513235, -583551, -660261, -743690, -834171, -932041, -1037642, -1151324, -1273443, -1404358]]

set_option maxRecDepth 100000 in
theorem slopes9_valid : slopesValid 9 (16 * factor) 3 (phi.base.map (Coeff.at 0))
    (phi.stars.map fun A ↦ A.map (Coeff.at 0)) slopes9 = true := by
  decide +kernel

end ClearSets.FourRows.Rows9
