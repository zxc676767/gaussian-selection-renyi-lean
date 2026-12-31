import Slide11Fine
import Slide11Cell136
import Slide11Cell137
import Slide11Cell138
import Slide11Cell139
import Slide11Cell140
import Slide11Cell141
import Slide11Cell142
import Slide11Cell143
import Slide11Cell144

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_136 : slide11FineOK slide11Stored136 (-117043) (-92274) (10651) 13375844 [(20, 14189520), (22, 14370826), (23, 14500968), (28, 15118946), (32, 18171596), (37, 20884609)] = true := by decide +kernel

theorem slide11_fine_137 : slide11FineOK slide11Stored137 (-142756) (-117043) (12991) 13389351 [(20, 14203632), (22, 14382570), (23, 14515462), (28, 15134884), (32, 18191005), (37, 20889702)] = true := by decide +kernel

theorem slide11_fine_138 : slide11FineOK slide11Stored138 (-169514) (-142756) (15426) 13403409 [(20, 14218349), (22, 14394813), (23, 14530451), (28, 15151419), (32, 18211168), (37, 20895003)] = true := by decide +kernel

theorem slide11_fine_139 : slide11FineOK slide11Stored139 (-197392) (-169514) (17963) 13418053 [(20, 14233625), (22, 14407535), (23, 14546158), (28, 15168651), (32, 18232175), (37, 20900528)] = true := by decide +kernel

theorem slide11_fine_140 : slide11FineOK slide11Stored140 (-226500) (-197392) (20612) 13433346 [(20, 14249587), (22, 14420818), (23, 14562512), (28, 15186605), (32, 18254080), (37, 20906298)] = true := by decide +kernel

theorem slide11_fine_141 : slide11FineOK slide11Stored141 (-256937) (-226500) (23382) 13449335 [(20, 14266220), (22, 14434689), (23, 14579679), (28, 15205377), (32, 18276979), (37, 20912334)] = true := by decide +kernel

theorem slide11_fine_142 : slide11FineOK slide11Stored142 (-288835) (-256937) (26285) 13466095 [(20, 14283653), (22, 14449217), (23, 14597638), (28, 15225012), (32, 18300948), (37, 20918661)] = true := by decide +kernel

theorem slide11_fine_143 : slide11FineOK slide11Stored143 (-322336) (-288835) (29334) 13483699 [(20, 14301950), (22, 14464458), (23, 14616493), (28, 15245602), (32, 18326096), (37, 20925308)] = true := by decide +kernel

theorem slide11_fine_144 : slide11FineOK slide11Stored144 (-357594) (-322336) (32543) 13502229 [(20, 14321172), (22, 14480484), (23, 14636355), (28, 15267249), (32, 18352539), (37, 20932307)] = true := by decide +kernel

end Selection
