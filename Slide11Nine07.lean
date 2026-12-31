import Slide11Fine
import Slide11Cell64
import Slide11Cell65
import Slide11Cell66
import Slide11Cell67
import Slide11Cell68
import Slide11Cell69
import Slide11Cell70
import Slide11Cell71
import Slide11Cell72

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_64 : slide11FineOK slide11Stored64 (911392) (924904) (-82968) 13120491 [(21, 13853711), (24, 13984779), (26, 14035150), (27, 14156929), (29, 14704301), (32, 17392201), (37, 20681856)] = true := by decide +kernel

theorem slide11_fine_65 : slide11FineOK slide11Stored65 (898055) (911392) (-81753) 13127798 [(21, 13861569), (24, 13992177), (26, 14041507), (27, 14164685), (29, 14712680), (32, 17402319), (37, 20684475)] = true := by decide +kernel

theorem slide11_fine_66 : slide11FineOK slide11Stored66 (884883) (898055) (-80553) 13135015 [(21, 13869331), (24, 13999411), (26, 14047834), (27, 14172367), (29, 14720958), (32, 17412312), (37, 20687062)] = true := by decide +kernel

theorem slide11_fine_67 : slide11FineOK slide11Stored67 (871853) (884883) (-79366) 13142157 [(21, 13877053), (24, 14006609), (26, 14054017), (27, 14179927), (29, 14729128), (32, 17422183), (37, 20689620)] = true := by decide +kernel

theorem slide11_fine_68 : slide11FineOK slide11Stored68 (858954) (871853) (-78191) 13149227 [(21, 13884706), (24, 14013668), (26, 14060175), (27, 14187427), (29, 14737217), (32, 17431955), (37, 20692154)] = true := by decide +kernel

theorem slide11_fine_69 : slide11FineOK slide11Stored69 (846175) (858954) (-77027) 13156231 [(21, 13892296), (24, 13987891), (25, 14028747), (26, 14066320), (27, 14194871), (29, 14745231), (32, 17441633), (37, 20694664)] = true := by decide +kernel

theorem slide11_fine_70 : slide11FineOK slide11Stored70 (833506) (846175) (-75873) 13163175 [(21, 13899834), (24, 13995417), (25, 14035461), (26, 14072462), (27, 14202260), (29, 14753176), (32, 17451227), (37, 20697152)] = true := by decide +kernel

theorem slide11_fine_71 : slide11FineOK slide11Stored71 (820925) (833506) (-74727) 13170076 [(21, 13907388), (24, 14002982), (25, 14042103), (26, 14078431), (27, 14209555), (29, 14761046), (32, 17460740), (37, 20699624)] = true := by decide +kernel

theorem slide11_fine_72 : slide11FineOK slide11Stored72 (808496) (820925) (-73595) 13176861 [(21, 13914520), (24, 14010058), (25, 14048051), (26, 14085543), (27, 14217095), (29, 14768940), (32, 17470213), (37, 20702066)] = true := by decide +kernel

end Selection
