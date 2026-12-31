import Slide11Fine
import Slide11Cell163
import Slide11Cell164
import Slide11Cell165
import Slide11Cell166
import Slide11Cell167
import Slide11Cell168
import Slide11Cell169
import Slide11Cell170
import Slide11Cell171

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_163 : slide11FineOK slide11Stored163 (-1789859) (-1642224) (163115) 13938004 [(19, 14580758), (20, 14910514), (21, 15099146), (24, 15854397), (32, 19975601), (38, 21219054)] = true := by decide +kernel

theorem slide11_fine_164 : slide11FineOK slide11Stored164 (-1954344) (-1789859) (178155) 14021446 [(19, 14668463), (20, 14982673), (21, 15204556), (26, 16206505), (33, 21252331)] = true := by decide +kernel

theorem slide11_fine_165 : slide11FineOK slide11Stored165 (-2139184) (-1954344) (195072) 14115234 [(19, 14766696), (20, 15063481), (21, 15338340), (28, 16590617), (34, 21289823)] = true := by decide +kernel

theorem slide11_fine_166 : slide11FineOK slide11Stored166 (-2348879) (-2139184) (214286) 14221711 [(19, 14877698), (20, 15154844), (21, 15453756), (28, 16722595), (34, 21332484)] = true := by decide +kernel

theorem slide11_fine_167 : slide11FineOK slide11Stored167 (-2589296) (-2348879) (236347) 14343979 [(19, 15004353), (20, 15259220), (21, 15629367), (29, 17442452), (35, 21381568)] = true := by decide +kernel

theorem slide11_fine_168 : slide11FineOK slide11Stored168 (-2868190) (-2589296) (261986) 14486237 [(19, 15150357), (20, 15379841), (21, 15829525), (30, 18347238), (36, 21438753)] = true := by decide +kernel

theorem slide11_fine_169 : slide11FineOK slide11Stored169 (-3196000) (-2868190) (292194) 14654378 [(19, 15320428), (20, 15521079), (21, 16011467), (30, 18566436), (36, 21506319)] = true := by decide +kernel

theorem slide11_fine_170 : slide11FineOK slide11Stored170 (-3587095) (-3196000) (328348) 14020306 [(18, 15111194), (19, 15520402), (20, 15688898), (21, 16330714), (31, 19947656), (37, 21587455)] = true := by decide +kernel

theorem slide11_fine_171 : slide11FineOK slide11Stored171 (-4052103) (-3587095) (371517) 14242115 [(18, 15351888), (19, 15721214), (20, 15993688), (23, 17378700), (34, 21684723)] = true := by decide +kernel

end Selection
