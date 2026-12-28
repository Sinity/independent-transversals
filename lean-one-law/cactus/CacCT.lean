import CacC01
import CacC02
import CacC03
import CacC04
import CacC05

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Cactus

/-- all cycles and their reversals -/
def CT : Tb := [tc01_1, tc01_2, tc01_3, tc01_4, tc01_5, tc01_6, tc01_7, tc01_8, tc01_9, tc01_10, tc01_11, tc01_12, tc01_13, tc01_14, tc01_15, tc01_16, tc01_17, tc02_1, tc02_2, tc02_3, tc02_4, tc02_5, tc02_6, tc02_7, tc02_8, tc02_9, tc03_1, tc03_2, tc03_3, tc03_4, tc03_5, tc04_1, tc04_2, tc04_3, tc05_1]

theorem CT_ok : TbAll CT CRC := by
  intro c hc
  simp only [CT, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [oc01_1, oc01_2, oc01_3, oc01_4, oc01_5, oc01_6, oc01_7, oc01_8, oc01_9, oc01_10, oc01_11, oc01_12, oc01_13, oc01_14, oc01_15, oc01_16, oc01_17, oc02_1, oc02_2, oc02_3, oc02_4, oc02_5, oc02_6, oc02_7, oc02_8, oc02_9, oc03_1, oc03_2, oc03_3, oc03_4, oc03_5, oc04_1, oc04_2, oc04_3, oc05_1]

end Cactus
