import Slide11Fine
import Slide11Cell55
import Slide11Cell56
import Slide11Cell57
import Slide11Cell58
import Slide11Cell59
import Slide11Cell60
import Slide11Cell61
import Slide11Cell62
import Slide11Cell63

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_55 : slide11FineOK slide11Stored55 (1041377) (1057298) (-94812) 13049294 [(21, 13817980), (25, 13919226), (26, 13973260), (27, 14081416), (29, 14622379), (32, 17293345), (37, 20656347)] = true := by decide +kernel

theorem slide11_fine_56 : slide11FineOK slide11Stored56 (1025817) (1041377) (-93394) 13057814 [(21, 13827004), (25, 13928152), (26, 13980688), (27, 14090478), (29, 14632220), (32, 17305208), (37, 20659399)] = true := by decide +kernel

theorem slide11_fine_57 : slide11FineOK slide11Stored57 (1010586) (1025817) (-92006) 13066155 [(21, 13835875), (25, 13936888), (26, 13987939), (27, 14099308), (29, 14641835), (32, 17316807), (37, 20662388)] = true := by decide +kernel

theorem slide11_fine_58 : slide11FineOK slide11Stored58 (995661) (1010586) (-90646) 13074329 [(21, 13844570), (25, 13945420), (26, 13995045), (27, 14107972), (29, 14651252), (32, 17328168), (37, 20665316)] = true := by decide +kernel

theorem slide11_fine_59 : slide11FineOK slide11Stored59 (981021) (995661) (-89312) 13082347 [(21, 13853106), (25, 13953761), (26, 14002019), (27, 14116479), (29, 14660484), (32, 17339307), (37, 20668189)] = true := by decide +kernel

theorem slide11_fine_60 : slide11FineOK slide11Stored60 (966644) (981021) (-88002) 13090222 [(21, 13821274), (24, 13953825), (26, 14008861), (27, 14124829), (29, 14669543), (32, 17350239), (37, 20671010)] = true := by decide +kernel

theorem slide11_fine_61 : slide11FineOK slide11Stored61 (952508) (966644) (-86714) 13097966 [(21, 13829562), (24, 13961797), (26, 14015573), (27, 14133027), (29, 14678440), (32, 17360981), (37, 20673785)] = true := by decide +kernel

theorem slide11_fine_62 : slide11FineOK slide11Stored62 (938602) (952508) (-85447) 13105582 [(21, 13837704), (24, 13969564), (26, 14022224), (27, 14141135), (29, 14687200), (32, 17371550), (37, 20676514)] = true := by decide +kernel

theorem slide11_fine_63 : slide11FineOK slide11Stored63 (924904) (938602) (-84199) 13113086 [(21, 13845747), (24, 13977216), (26, 14028752), (27, 14149099), (29, 14695816), (32, 17381951), (37, 20679203)] = true := by decide +kernel

end Selection
