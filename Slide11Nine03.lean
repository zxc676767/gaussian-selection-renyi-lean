import Slide11Fine
import Slide11Cell28
import Slide11Cell29
import Slide11Cell30
import Slide11Cell31
import Slide11Cell32
import Slide11Cell33
import Slide11Cell34
import Slide11Cell35
import Slide11Cell36

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_28 : slide11FineOK slide11Stored28 (1748477) (1795692) (-159333) 12811374 [(22, 13540119), (27, 13668136), (28, 13761412), (29, 14063845), (31, 15297625), (35, 20517942)] = true := by decide +kernel

theorem slide11_fine_29 : slide11FineOK slide11Stored29 (1703933) (1748477) (-155263) 12685243 [(21, 13544591), (27, 13693153), (28, 13783068), (29, 14090931), (31, 15328466), (35, 20526645)] = true := by decide +kernel

theorem slide11_fine_30 : slide11FineOK slide11Stored30 (1661756) (1703933) (-151410) 12708524 [(21, 13493136), (26, 13699227), (28, 13803526), (29, 14116551), (31, 15357616), (35, 20534887)] = true := by decide +kernel

theorem slide11_fine_31 : slide11FineOK slide11Stored31 (1621695) (1661756) (-147751) 12730638 [(21, 13517323), (26, 13661759), (27, 13738254), (28, 13822996), (29, 14140888), (31, 15385270), (35, 20542717)] = true := by decide +kernel

theorem slide11_fine_32 : slide11FineOK slide11Stored32 (1583521) (1621695) (-144265) 12751712 [(21, 13540508), (26, 13685128), (27, 13758454), (28, 13841538), (29, 14164059), (31, 15411581), (35, 20550180)] = true := by decide +kernel

theorem slide11_fine_33 : slide11FineOK slide11Stored33 (1547258) (1583521) (-140954) 12771697 [(21, 13562248), (26, 13706985), (27, 13776607), (28, 13860977), (29, 14186518), (31, 15436793), (35, 20557271)] = true := by decide +kernel

theorem slide11_fine_34 : slide11FineOK slide11Stored34 (1512929) (1547258) (-137820) 12790577 [(21, 13582448), (26, 13726988), (27, 13793266), (28, 13881181), (29, 14208190), (31, 15460874), (35, 20563985)] = true := by decide +kernel

theorem slide11_fine_35 : slide11FineOK slide11Stored35 (1480336) (1512929) (-134845) 12808500 [(21, 13601654), (26, 13745920), (27, 13809069), (28, 13900340), (29, 14228710), (31, 15483698), (35, 20570361)] = true := by decide +kernel

theorem slide11_fine_36 : slide11FineOK slide11Stored36 (1449306) (1480336) (-132013) 12825562 [(21, 13619977), (26, 13763895), (27, 13824080), (28, 13918558), (29, 14248197), (31, 15505394), (35, 20576431)] = true := by decide +kernel

end Selection
