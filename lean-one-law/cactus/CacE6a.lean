import CacE0
import CacWT

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Cactus

def lS6a : Lv := [([51808,12,34816,3238,12,34816,3238], [53379909319,53379909271])]

theorem lS6a_ok : lS6a.all (extOk F1 WT lR7) = true := by decide +kernel

end Cactus
