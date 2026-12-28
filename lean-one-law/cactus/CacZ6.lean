import CacStep
import CacCT

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Cactus

def lZ6 : Lv := [([51808,12,34816,3238,12,34816,3238], [3,3,3,3,3,3,6,6,3,3,3,3,6,6,3,3,3,3,6,6,3,3,3,3])]

theorem lZ6_ok : lZ6.all (closeAll CT 0) = true := by decide +kernel

end Cactus
