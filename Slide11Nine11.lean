import Slide11Fine
import Slide11Cell100
import Slide11Cell101
import Slide11Cell102
import Slide11Cell103
import Slide11Cell104
import Slide11Cell105
import Slide11Cell106
import Slide11Cell107
import Slide11Cell108

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_100 : slide11FineOK slide11Stored100 (479093) (491221) (-43602) 13062066 [(20, 13855769), (22, 14066286), (23, 14148094), (24, 14180737), (25, 14234878), (27, 14453437), (30, 15412291), (34, 19854126), (39, 20766870)] = true := by decide +kernel

theorem slide11_fine_101 : slide11FineOK slide11Stored101 (466844) (479093) (-42487) 13068529 [(20, 13862743), (22, 14073419), (23, 14154863), (24, 14186578), (25, 14255854), (28, 14634924), (31, 16590064), (36, 20769283)] = true := by decide +kernel

theorem slide11_fine_102 : slide11FineOK slide11Stored102 (454463) (466844) (-41360) 13075062 [(20, 13869794), (22, 14080639), (23, 14161661), (24, 14192492), (25, 14262856), (28, 14642460), (31, 16598799), (36, 20771722)] = true := by decide +kernel

theorem slide11_fine_103 : slide11FineOK slide11Stored103 (441994) (454463) (-40225) 13081638 [(20, 13876846), (22, 14087691), (23, 14167610), (24, 14199175), (25, 14270439), (28, 14650164), (31, 16607653), (36, 20774179)] = true := by decide +kernel

theorem slide11_fine_104 : slide11FineOK slide11Stored104 (429415) (441994) (-39080) 13088271 [(20, 13883969), (22, 14094844), (23, 14173724), (24, 14205869), (25, 14277951), (28, 14657907), (31, 16616571), (36, 20776658)] = true := by decide +kernel

theorem slide11_fine_105 : slide11FineOK slide11Stored105 (416726) (429415) (-37925) 13094962 [(20, 13891144), (22, 14102002), (23, 14179711), (24, 14220729), (26, 14364616), (29, 15155122), (33, 19022666), (38, 20779159)] = true := by decide +kernel

theorem slide11_fine_106 : slide11FineOK slide11Stored106 (403916) (416726) (-36759) 13101716 [(20, 13898386), (22, 14109215), (23, 14185734), (24, 14227838), (26, 14372356), (29, 15163333), (33, 19033021), (38, 20781684)] = true := by decide +kernel

theorem slide11_fine_107 : slide11FineOK slide11Stored107 (390962) (403916) (-35580) 13108545 [(20, 13905719), (22, 14116545), (23, 14191902), (24, 14234930), (26, 14380121), (29, 15171617), (33, 19043479), (38, 20784237)] = true := by decide +kernel

theorem slide11_fine_108 : slide11FineOK slide11Stored108 (377855) (390962) (-34387) 13115455 [(20, 13913137), (22, 14123938), (23, 14198092), (24, 14242181), (26, 14387979), (29, 15179999), (33, 19054059), (38, 20786821)] = true := by decide +kernel

end Selection
