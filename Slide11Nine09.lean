import Slide11Fine
import Slide11Cell82
import Slide11Cell83
import Slide11Cell84
import Slide11Cell85
import Slide11Cell86
import Slide11Cell87
import Slide11Cell88
import Slide11Cell89
import Slide11Cell90

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_82 : slide11FineOK slide11Stored82 (689456) (701085) (-62754) 12951004 [(20, 13881165), (23, 14028766), (24, 14077220), (25, 14105404), (26, 14167249), (28, 14498678), (31, 16034410), (35, 20725466)] = true := by decide +kernel

theorem slide11_fine_83 : slide11FineOK slide11Stored83 (677848) (689456) (-61697) 12957137 [(20, 13887903), (23, 14035574), (24, 14083627), (25, 14111002), (26, 14173864), (28, 14505748), (31, 16042452), (35, 20727749)] = true := by decide +kernel

theorem slide11_fine_84 : slide11FineOK slide11Stored84 (666251) (677848) (-60641) 12963264 [(20, 13894646), (23, 14042390), (24, 14089992), (25, 14116597), (26, 14180473), (28, 14512805), (31, 16050482), (35, 20730030)] = true := by decide +kernel

theorem slide11_fine_85 : slide11FineOK slide11Stored85 (654653) (666251) (-59585) 12969390 [(20, 13901402), (23, 14049231), (24, 14096330), (25, 14122179), (26, 14187075), (28, 14519853), (31, 16058508), (35, 20732311)] = true := by decide +kernel

theorem slide11_fine_86 : slide11FineOK slide11Stored86 (643077) (654653) (-58531) 12975504 [(20, 13908049), (23, 14055900), (24, 14102129), (25, 14128292), (26, 14193946), (28, 14526964), (31, 16066550), (35, 20734588)] = true := by decide +kernel

theorem slide11_fine_87 : slide11FineOK slide11Stored87 (631523) (643077) (-57479) 12981606 [(20, 13914657), (23, 14062499), (24, 14107746), (25, 14134598), (26, 14200862), (28, 14534078), (31, 16473495), (36, 20736861)] = true := by decide +kernel

theorem slide11_fine_88 : slide11FineOK slide11Stored88 (619991) (631523) (-56429) 12987695 [(20, 13921223), (23, 14069020), (24, 14113236), (25, 14141063), (26, 14207815), (28, 14541195), (31, 16481688), (36, 20739131)] = true := by decide +kernel

theorem slide11_fine_89 : slide11FineOK slide11Stored89 (608458) (619991) (-55379) 12993785 [(20, 13782236), (22, 14053512), (24, 14118838), (25, 14147398), (26, 14214650), (28, 14548276), (31, 16489864), (36, 20741400)] = true := by decide +kernel

theorem slide11_fine_90 : slide11FineOK slide11Stored90 (596915) (608458) (-54328) 12999880 [(20, 13788797), (22, 13998132), (23, 14082196), (24, 14124421), (25, 14153770), (26, 14221473), (28, 14555356), (31, 16498044), (36, 20743672)] = true := by decide +kernel

end Selection
