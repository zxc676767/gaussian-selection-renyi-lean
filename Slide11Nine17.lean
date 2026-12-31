import Slide11Fine
import Slide11Cell154
import Slide11Cell155
import Slide11Cell156
import Slide11Cell157
import Slide11Cell158
import Slide11Cell159
import Slide11Cell160
import Slide11Cell161
import Slide11Cell162

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_154 : slide11FineOK slide11Stored154 (-857229) (-791203) (78034) 13764666 [(20, 14434090), (21, 14621426), (22, 14740434), (25, 15208588), (31, 17523168), (36, 21031771)] = true := by decide +kernel

theorem slide11_fine_155 : slide11FineOK slide11Stored155 (-928218) (-857229) (84501) 13801812 [(20, 14472697), (21, 14653262), (22, 14787037), (26, 15298047), (31, 17573158), (36, 21045948)] = true := by decide +kernel

theorem slide11_fine_156 : slide11FineOK slide11Stored156 (-1004867) (-928218) (91485) 13841936 [(20, 14514277), (21, 14687564), (22, 14844520), (27, 15569013), (32, 19381079), (38, 21061270)] = true := by decide +kernel

theorem slide11_fine_157 : slide11FineOK slide11Stored157 (-1088007) (-1004867) (99062) 13885482 [(20, 14559253), (21, 14724693), (22, 14905957), (28, 15864919), (33, 20816001), (39, 21077906)] = true := by decide +kernel

theorem slide11_fine_158 : slide11FineOK slide11Stored158 (-1178628) (-1088007) (107323) 13932987 [(20, 14608114), (21, 14765074), (22, 14956235), (28, 15985800), (34, 21096058)] = true := by decide +kernel

theorem slide11_fine_159 : slide11FineOK slide11Stored159 (-1277917) (-1178628) (116377) 13677802 [(19, 14306296), (20, 14661424), (21, 14809226), (22, 15011387), (28, 16047617), (34, 21115970)] = true := by decide +kernel

theorem slide11_fine_160 : slide11FineOK slide11Stored160 (-1387333) (-1277917) (126358) 13733483 [(19, 14365029), (20, 14719911), (21, 14857772), (22, 15112446), (29, 16657813), (35, 21137942)] = true := by decide +kernel

theorem slide11_fine_161 : slide11FineOK slide11Stored161 (-1508655) (-1387333) (137430) 13795268 [(19, 14430188), (20, 14784364), (21, 14911507), (22, 15180007), (29, 16735804), (35, 21162342)] = true := by decide +kernel

theorem slide11_fine_162 : slide11FineOK slide11Stored162 (-1642224) (-1508655) (149626) 13863103 [(19, 14501812), (20, 14845558), (21, 14979488), (22, 15302711), (30, 17088220), (35, 21189252)] = true := by decide +kernel

end Selection
