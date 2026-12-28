import CacW01
import CacW02
import CacW03
import CacW04
import CacW05
import CacW06
import CacW07
import CacW08
import CacW09
import CacW10
import CacW11
import CacW12
import CacW13

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Cactus

/-- all windows and their reversals -/
def WT : Tb := [tw01_1, tw01_2, tw01_3, tw01_4, tw01_5, tw01_6, tw01_7, tw01_8, tw01_9, tw01_10, tw01_11, tw01_12, tw01_13, tw01_14, tw02_1, tw02_2, tw02_3, tw03_1, tw03_2, tw04_1, tw04_2, tw04_3, tw05_1, tw05_2, tw05_3, tw05_4, tw06_1, tw07_1, tw08_1, tw09_1, tw10_1, tw11_1, tw12_1, tw13_1]

theorem WT_ok : TbAll WT WRem := by
  intro c hc
  simp only [WT, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ow01_1, ow01_2, ow01_3, ow01_4, ow01_5, ow01_6, ow01_7, ow01_8, ow01_9, ow01_10, ow01_11, ow01_12, ow01_13, ow01_14, ow02_1, ow02_2, ow02_3, ow03_1, ow03_2, ow04_1, ow04_2, ow04_3, ow05_1, ow05_2, ow05_3, ow05_4, ow06_1, ow07_1, ow08_1, ow09_1, ow10_1, ow11_1, ow12_1, ow13_1]

end Cactus
