import Slide11Fine
import Slide11Cell145
import Slide11Cell146
import Slide11Cell147
import Slide11Cell148
import Slide11Cell149
import Slide11Cell150
import Slide11Cell151
import Slide11Cell152
import Slide11Cell153

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_145 : slide11FineOK slide11Stored145 (-394785) (-357594) (35928) 13521777 [(20, 14178313), (21, 14386170), (22, 14497370), (23, 14696016), (29, 15735954), (34, 20939012)] = true := by decide +kernel

theorem slide11_fine_146 : slide11FineOK slide11Stored146 (-434105) (-394785) (39507) 13542449 [(20, 14200144), (21, 14407654), (22, 14515210), (23, 14718220), (29, 15760931), (34, 20947503)] = true := by decide +kernel

theorem slide11_fine_147 : slide11FineOK slide11Stored147 (-475775) (-434105) (43300) 13564360 [(20, 14223288), (21, 14430332), (22, 14534115), (23, 14741771), (29, 15787376), (34, 20955784)] = true := by decide +kernel

theorem slide11_fine_148 : slide11FineOK slide11Stored148 (-520056) (-475775) (47331) 13587653 [(20, 14247904), (21, 14454360), (22, 14554177), (23, 14766776), (29, 15815438), (34, 20964589)] = true := by decide +kernel

theorem slide11_fine_149 : slide11FineOK slide11Stored149 (-567246) (-520056) (51627) 13612488 [(20, 14274167), (21, 14479867), (22, 14575530), (23, 14793414), (29, 15845303), (34, 20973976)] = true := by decide +kernel

theorem slide11_fine_150 : slide11FineOK slide11Stored150 (-617683) (-567246) (56219) 13639046 [(20, 14302281), (21, 14506986), (22, 14598340), (23, 14821887), (29, 15877183), (34, 20984015)] = true := by decide +kernel

theorem slide11_fine_151 : slide11FineOK slide11Stored151 (-671763) (-617683) (61143) 13667541 [(20, 14332493), (21, 14535892), (22, 14622771), (23, 14893555), (30, 16445559), (35, 20994785)] = true := by decide +kernel

theorem slide11_fine_152 : slide11FineOK slide11Stored152 (-729548) (-671763) (66405) 13697870 [(20, 14364419), (21, 14563958), (22, 14651777), (23, 14927439), (30, 16483820), (35, 21006300)] = true := by decide +kernel

theorem slide11_fine_153 : slide11FineOK slide11Stored153 (-791203) (-729548) (72020) 13730123 [(20, 14398100), (21, 14591751), (22, 14696731), (24, 15032174), (30, 16524921), (35, 21018594)] = true := by decide +kernel

end Selection
