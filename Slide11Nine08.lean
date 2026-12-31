import Slide11Fine
import Slide11Cell73
import Slide11Cell74
import Slide11Cell75
import Slide11Cell76
import Slide11Cell77
import Slide11Cell78
import Slide11Cell79
import Slide11Cell80
import Slide11Cell81

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_73 : slide11FineOK slide11Stored73 (796188) (808496) (-72474) 13183588 [(21, 13921673), (24, 14017158), (25, 14054033), (26, 14092339), (27, 14224470), (29, 14776722), (32, 17479570), (37, 20704484)] = true := by decide +kernel

theorem slide11_fine_74 : slide11FineOK slide11Stored74 (784001) (796188) (-71364) 13190245 [(21, 13928707), (24, 14024104), (25, 14059889), (26, 14099253), (27, 14269972), (30, 15212742), (34, 19599834), (39, 20706879)] = true := by decide +kernel

theorem slide11_fine_75 : slide11FineOK slide11Stored75 (771923) (784001) (-70264) 13196842 [(21, 13935681), (24, 14030966), (25, 14065692), (26, 14106123), (27, 14277265), (30, 15220664), (34, 19609940), (39, 20709253)] = true := by decide +kernel

theorem slide11_fine_76 : slide11FineOK slide11Stored76 (759944) (771923) (-69173) 12913755 [(20, 13840410), (23, 14027386), (25, 14071452), (26, 14112961), (27, 14284492), (30, 15228518), (34, 19619961), (39, 20711608)] = true := by decide +kernel

theorem slide11_fine_77 : slide11FineOK slide11Stored77 (748041) (759944) (-68089) 12920046 [(20, 13847300), (23, 14034165), (25, 14077158), (26, 14119643), (27, 14291616), (30, 15236305), (34, 19629902), (39, 20713947)] = true := by decide +kernel

theorem slide11_fine_78 : slide11FineOK slide11Stored78 (736214) (748041) (-67012) 12926296 [(20, 13854122), (23, 14040755), (25, 14082844), (26, 14126418), (27, 14298733), (30, 15244052), (34, 19639786), (39, 20716272)] = true := by decide +kernel

theorem slide11_fine_79 : slide11FineOK slide11Stored79 (724454) (736214) (-65941) 12932512 [(20, 13860911), (23, 14047282), (25, 14088511), (26, 14147253), (28, 14477309), (31, 16010137), (35, 20718584)] = true := by decide +kernel

theorem slide11_fine_80 : slide11FineOK slide11Stored80 (712748) (724454) (-64875) 12938697 [(20, 13867678), (23, 14053780), (25, 14094153), (26, 14153939), (28, 14484462), (31, 16018259), (35, 20720886)] = true := by decide +kernel

theorem slide11_fine_81 : slide11FineOK slide11Stored81 (701085) (712748) (-63813) 12944860 [(20, 13874427), (23, 14021966), (24, 14070789), (25, 14099782), (26, 14160603), (28, 14491583), (31, 16026348), (35, 20723179)] = true := by decide +kernel

end Selection
