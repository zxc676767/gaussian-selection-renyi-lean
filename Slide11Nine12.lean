import Slide11Fine
import Slide11Cell109
import Slide11Cell110
import Slide11Cell111
import Slide11Cell112
import Slide11Cell113
import Slide11Cell114
import Slide11Cell115
import Slide11Cell116
import Slide11Cell117

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_109 : slide11FineOK slide11Stored109 (364583) (377855) (-33179) 13122451 [(20, 13920646), (22, 14131408), (23, 14204334), (24, 14249569), (26, 14395929), (29, 15188486), (33, 19064769), (38, 20789438)] = true := by decide +kernel

theorem slide11_fine_110 : slide11FineOK slide11Stored110 (351135) (364583) (-31955) 13129540 [(20, 13928253), (22, 14138949), (23, 14210631), (24, 14257113), (26, 14403985), (29, 15197085), (33, 19075620), (38, 20792090)] = true := by decide +kernel

theorem slide11_fine_111 : slide11FineOK slide11Stored111 (337489) (351135) (-30713) 13136733 [(20, 13935980), (22, 14146630), (23, 14217050), (24, 14264714), (26, 14412116), (29, 15205795), (33, 19086619), (38, 20794781)] = true := by decide +kernel

theorem slide11_fine_112 : slide11FineOK slide11Stored112 (323633) (337489) (-29452) 13144035 [(20, 13943821), (22, 14154390), (23, 14223536), (24, 14272500), (26, 14420379), (29, 15214642), (33, 19097787), (38, 20797514)] = true := by decide +kernel

theorem slide11_fine_113 : slide11FineOK slide11Stored113 (309547) (323633) (-28170) 13151459 [(20, 13951800), (22, 14162294), (23, 14230137), (24, 14294810), (27, 14555978), (30, 15523330), (34, 19995155), (39, 20800292)] = true := by decide +kernel

theorem slide11_fine_114 : slide11FineOK slide11Stored114 (295220) (309547) (-26866) 13159010 [(20, 13959910), (22, 14170286), (23, 14236833), (24, 14302904), (27, 14564618), (30, 15532700), (34, 20007048), (39, 20803119)] = true := by decide +kernel

theorem slide11_fine_115 : slide11FineOK slide11Stored115 (280628) (295220) (-25538) 13166700 [(20, 13968178), (22, 14178441), (23, 14243656), (24, 14311112), (27, 14659261), (31, 16721889), (36, 20805998)] = true := by decide +kernel

theorem slide11_fine_116 : slide11FineOK slide11Stored116 (265750) (280628) (-24184) 13174540 [(20, 13976611), (22, 14186751), (23, 14250606), (24, 14319480), (27, 14668266), (31, 16732390), (36, 20808934)] = true := by decide +kernel

theorem slide11_fine_117 : slide11FineOK slide11Stored117 (250565) (265750) (-22802) 13182543 [(20, 13985224), (22, 14195226), (23, 14257692), (24, 14328026), (27, 14677446), (31, 16743103), (36, 20811931)] = true := by decide +kernel

end Selection
