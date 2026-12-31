import Slide11Fine
import Slide11Cell91
import Slide11Cell92
import Slide11Cell93
import Slide11Cell94
import Slide11Cell95
import Slide11Cell96
import Slide11Cell97
import Slide11Cell98
import Slide11Cell99

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_91 : slide11FineOK slide11Stored91 (585360) (596915) (-53276) 13005980 [(20, 13795359), (22, 14004797), (23, 14088724), (24, 14129939), (25, 14160276), (26, 14228347), (28, 14562457), (31, 16506238), (36, 20745946)] = true := by decide +kernel

theorem slide11_fine_92 : slide11FineOK slide11Stored92 (573783) (585360) (-52222) 13012091 [(20, 13801935), (22, 14011478), (23, 14095254), (24, 14135471), (25, 14166809), (26, 14235214), (28, 14569564), (31, 16514444), (36, 20748224)] = true := by decide +kernel

theorem slide11_fine_93 : slide11FineOK slide11Stored93 (562172) (573783) (-51165) 13018220 [(20, 13808532), (22, 14018184), (23, 14101800), (24, 14141021), (25, 14187884), (27, 14403504), (30, 15357988), (34, 19784997), (39, 20750510)] = true := by decide +kernel

theorem slide11_fine_94 : slide11FineOK slide11Stored94 (550518) (562172) (-50104) 13024372 [(20, 13815155), (22, 14024919), (23, 14108358), (24, 14146589), (25, 14194446), (27, 14410528), (30, 15365615), (34, 19794707), (39, 20752804)] = true := by decide +kernel

theorem slide11_fine_95 : slide11FineOK slide11Stored95 (538808) (550518) (-49038) 13030552 [(20, 13821812), (22, 14031695), (23, 14114950), (24, 14152179), (25, 14201022), (27, 14417572), (30, 15373272), (34, 19804457), (39, 20755110)] = true := by decide +kernel

theorem slide11_fine_96 : slide11FineOK slide11Stored96 (527033) (538808) (-47966) 13036767 [(20, 13828508), (22, 14038515), (23, 14121565), (24, 14157794), (25, 14207647), (27, 14424648), (30, 15380970), (34, 19814257), (39, 20757428)] = true := by decide +kernel

theorem slide11_fine_97 : slide11FineOK slide11Stored97 (515180) (527033) (-46887) 13043023 [(20, 13835250), (22, 14045390), (23, 14128225), (24, 14163431), (25, 14214307), (27, 14431758), (30, 15388712), (34, 19824115), (39, 20759762)] = true := by decide +kernel

theorem slide11_fine_98 : slide11FineOK slide11Stored98 (503250) (515180) (-45801) 13049318 [(20, 13842029), (22, 14052279), (23, 14134781), (24, 14169157), (25, 14221146), (27, 14438943), (30, 15396515), (34, 19834045), (39, 20762112)] = true := by decide +kernel

theorem slide11_fine_99 : slide11FineOK slide11Stored99 (491221) (503250) (-44706) 13055666 [(20, 13848875), (22, 14059269), (23, 14141494), (24, 14174879), (25, 14227924), (27, 14446147), (30, 15404366), (34, 19844041), (39, 20764481)] = true := by decide +kernel

end Selection
