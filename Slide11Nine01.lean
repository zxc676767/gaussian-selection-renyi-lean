import Slide11Fine
import Slide11Cell10
import Slide11Cell11
import Slide11Cell12
import Slide11Cell13
import Slide11Cell14
import Slide11Cell15
import Slide11Cell16
import Slide11Cell17
import Slide11Cell18

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_10 : slide11FineOK slide11Stored10 (3977040) (4375036) (-364534) 11839321 [(27, 12641447), (30, 12913986), (31, 13496692), (34, 15834816), (37, 20084030)] = true := by decide +kernel

theorem slide11_fine_11 : slide11FineOK slide11Stored11 (3655593) (3977040) (-334694) 11964139 [(26, 12672134), (29, 12890699), (30, 13086769), (31, 13717081), (34, 16109541), (37, 20146536)] = true := by decide +kernel

theorem slide11_fine_12 : slide11FineOK slide11Stored12 (3387366) (3655593) (-309868) 12124843 [(26, 12843910), (29, 13047340), (30, 13228388), (31, 13898614), (34, 16820025), (38, 20198694)] = true := by decide +kernel

theorem slide11_fine_13 : slide11FineOK slide11Stored13 (3163529) (3387366) (-289198) 12221411 [(25, 12976876), (29, 13165185), (30, 13368438), (31, 14056815), (34, 17015633), (38, 20242226)] = true := by decide +kernel

theorem slide11_fine_14 : slide11FineOK slide11Stored14 (2973354) (3163529) (-271668) 12296831 [(24, 13086373), (29, 13263481), (30, 13489538), (31, 14190466), (34, 17180629), (38, 20279221)] = true := by decide +kernel

theorem slide11_fine_15 : slide11FineOK slide11Stored15 (2808913) (2973354) (-256532) 12338071 [(23, 12999160), (28, 13223296), (29, 13347736), (30, 13593908), (31, 14304936), (34, 17321971), (38, 20311219)] = true := by decide +kernel

theorem slide11_fine_16 : slide11FineOK slide11Stored16 (2664944) (2808913) (-243296) 12421509 [(23, 13087747), (28, 13306312), (29, 13422937), (30, 13794326), (32, 15604000), (36, 20339244)] = true := by decide +kernel

theorem slide11_fine_17 : slide11FineOK slide11Stored17 (2539265) (2664944) (-231753) 12493705 [(23, 13163597), (28, 13369900), (29, 13499294), (30, 13878923), (32, 15701579), (36, 20363716)] = true := by decide +kernel

theorem slide11_fine_18 : slide11FineOK slide11Stored18 (2428325) (2539265) (-221572) 12428172 [(22, 13209803), (28, 13425698), (29, 13567006), (30, 13952747), (32, 15787218), (36, 20385326)] = true := by decide +kernel

end Selection
