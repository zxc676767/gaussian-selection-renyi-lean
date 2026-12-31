import Slide11Fine
import Slide11Cell46
import Slide11Cell47
import Slide11Cell48
import Slide11Cell49
import Slide11Cell50
import Slide11Cell51
import Slide11Cell52
import Slide11Cell53
import Slide11Cell54

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_46 : slide11FineOK slide11Stored46 (1201343) (1222027) (-109394) 12961692 [(21, 13725249), (25, 13826311), (26, 13896756), (27, 13951972), (28, 14104721), (30, 14939308), (34, 18680776), (38, 20624984)] = true := by decide +kernel

theorem slide11_fine_47 : slide11FineOK slide11Stored47 (1181360) (1201343) (-107572) 12972638 [(21, 13736836), (25, 13838005), (26, 13906366), (27, 13963439), (28, 14116955), (30, 14952492), (34, 18697437), (38, 20628901)] = true := by decide +kernel

theorem slide11_fine_48 : slide11FineOK slide11Stored48 (1162033) (1181360) (-105810) 12983221 [(21, 13748018), (25, 13849282), (26, 13915616), (27, 13974621), (28, 14128795), (30, 14965244), (34, 18713547), (38, 20632688)] = true := by decide +kernel

theorem slide11_fine_49 : slide11FineOK slide11Stored49 (1143309) (1162033) (-104103) 12993476 [(21, 13758866), (25, 13860198), (26, 13924585), (27, 13985443), (28, 14140222), (30, 14977581), (34, 19298749), (39, 20636359)] = true := by decide +kernel

theorem slide11_fine_50 : slide11FineOK slide11Stored50 (1125143) (1143309) (-102447) 13003424 [(21, 13769393), (25, 13870769), (26, 13933276), (27, 13995961), (28, 14151287), (30, 14989541), (34, 19314063), (39, 20639920)] = true := by decide +kernel

theorem slide11_fine_51 : slide11FineOK slide11Stored51 (1107492) (1125143) (-100838) 13013091 [(21, 13779634), (25, 13881029), (26, 13941714), (27, 14006183), (28, 14162012), (30, 15001148), (34, 19328930), (39, 20643381)] = true := by decide +kernel

theorem slide11_fine_52 : slide11FineOK slide11Stored52 (1090323) (1107492) (-99273) 13022493 [(21, 13789586), (25, 13890980), (26, 13949911), (27, 14016163), (28, 14172443), (30, 15012436), (34, 19343385), (39, 20646747)] = true := by decide +kernel

theorem slide11_fine_53 : slide11FineOK slide11Stored53 (1073602) (1090323) (-97749) 13031648 [(21, 13799276), (25, 13900647), (26, 13957891), (27, 14025901), (28, 14182593), (30, 15023423), (34, 19357455), (39, 20650026)] = true := by decide +kernel

theorem slide11_fine_54 : slide11FineOK slide11Stored54 (1057298) (1073602) (-96263) 13040575 [(21, 13808728), (25, 13910052), (26, 13965672), (27, 14035406), (28, 14192479), (30, 15034130), (34, 19371165), (39, 20653224)] = true := by decide +kernel

end Selection
