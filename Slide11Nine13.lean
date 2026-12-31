import Slide11Fine
import Slide11Cell118
import Slide11Cell119
import Slide11Cell120
import Slide11Cell121
import Slide11Cell122
import Slide11Cell123
import Slide11Cell124
import Slide11Cell125
import Slide11Cell126

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_118 : slide11FineOK slide11Stored118 (235061) (250565) (-21391) 13190712 [(20, 13994006), (22, 14203775), (23, 14264944), (24, 14336848), (27, 14686837), (31, 16754047), (36, 20814991)] = true := by decide +kernel

theorem slide11_fine_119 : slide11FineOK slide11Stored119 (219204) (235061) (-19948) 13199068 [(20, 14003005), (22, 14212575), (23, 14272343), (24, 14345800), (27, 14696408), (31, 16765224), (36, 20818121)] = true := by decide +kernel

theorem slide11_fine_120 : slide11FineOK slide11Stored120 (202964) (219204) (-18470) 13207626 [(20, 14012235), (22, 14221629), (23, 14279891), (24, 14369238), (28, 14796658), (31, 16776659), (36, 20821328)] = true := by decide +kernel

theorem slide11_fine_121 : slide11FineOK slide11Stored121 (186327) (202964) (-16956) 13216392 [(20, 14021675), (22, 14230736), (23, 14287692), (24, 14378709), (28, 14806802), (31, 16788384), (36, 20824613)] = true := by decide +kernel

theorem slide11_fine_122 : slide11FineOK slide11Stored122 (169372) (186327) (-15413) 13225312 [(20, 14031136), (22, 14238863), (23, 14296336), (24, 14389137), (28, 14817328), (31, 16800441), (36, 20827962)] = true := by decide +kernel

theorem slide11_fine_123 : slide11FineOK slide11Stored123 (152087) (169372) (-13840) 13234403 [(20, 14040754), (22, 14246972), (23, 14305365), (24, 14399768), (28, 14828073), (31, 16812740), (36, 20831376)] = true := by decide +kernel

theorem slide11_fine_124 : slide11FineOK slide11Stored124 (134461) (152087) (-12236) 13243671 [(20, 14050530), (22, 14255081), (23, 14323593), (25, 14489901), (29, 15396633), (34, 20140440), (39, 20834858)] = true := by decide +kernel

theorem slide11_fine_125 : slide11FineOK slide11Stored125 (116450) (134461) (-10597) 13253141 [(20, 14060538), (22, 14263485), (23, 14333289), (25, 14500875), (29, 15408278), (34, 20155433), (39, 20838417)] = true := by decide +kernel

theorem slide11_fine_126 : slide11FineOK slide11Stored126 (98033) (116450) (-8921) 13262824 [(20, 14070752), (22, 14271994), (23, 14343322), (25, 14512091), (29, 15420190), (34, 20170764), (39, 20842057)] = true := by decide +kernel

end Selection
