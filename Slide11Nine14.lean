import Slide11Fine
import Slide11Cell127
import Slide11Cell128
import Slide11Cell129
import Slide11Cell130
import Slide11Cell131
import Slide11Cell132
import Slide11Cell133
import Slide11Cell134
import Slide11Cell135

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_127 : slide11FineOK slide11Stored127 (79176) (98033) (-7205) 13272737 [(20, 14081204), (22, 14280705), (23, 14361537), (26, 14606671), (30, 15948497), (35, 20845784)] = true := by decide +kernel

theorem slide11_fine_128 : slide11FineOK slide11Stored128 (59847) (79176) (-5446) 13282897 [(20, 14091907), (22, 14289610), (23, 14372206), (26, 14618436), (30, 15961437), (35, 20849606)] = true := by decide +kernel

theorem slide11_fine_129 : slide11FineOK slide11Stored129 (40011) (59847) (-3641) 13293321 [(20, 14102874), (22, 14298721), (23, 14383205), (26, 14630493), (30, 15974710), (35, 20853528)] = true := by decide +kernel

theorem slide11_fine_130 : slide11FineOK slide11Stored130 (19627) (40011) (-1786) 13304033 [(20, 14114141), (22, 14308091), (23, 14394516), (26, 14642849), (30, 15988339), (35, 20857559)] = true := by decide +kernel

theorem slide11_fine_131 : slide11FineOK slide11Stored131 (-1362) (19627) (124) 13315065 [(20, 14125759), (22, 14317786), (23, 14406107), (26, 14655510), (30, 16002347), (35, 20861711)] = true := by decide +kernel

theorem slide11_fine_132 : slide11FineOK slide11Stored132 (-22989) (-1362) (2092) 13326427 [(20, 14137689), (22, 14327699), (23, 14433348), (27, 14845244), (31, 16937060), (36, 20865990)] = true := by decide +kernel

theorem slide11_fine_133 : slide11FineOK slide11Stored133 (-45307) (-22989) (4123) 13338154 [(20, 14149996), (22, 14337935), (23, 14445835), (27, 14858896), (31, 16952864), (36, 20870406)] = true := by decide +kernel

theorem slide11_fine_134 : slide11FineOK slide11Stored134 (-68384) (-45307) (6223) 13350280 [(20, 14162735), (22, 14348544), (23, 14458692), (27, 14872971), (31, 16969183), (36, 20874974)] = true := by decide +kernel

theorem slide11_fine_135 : slide11FineOK slide11Stored135 (-92274) (-68384) (8397) 13362831 [(20, 14175894), (22, 14359490), (23, 14472066), (27, 14887537), (31, 16986073), (36, 20879704)] = true := by decide +kernel

end Selection
