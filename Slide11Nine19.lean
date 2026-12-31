import Slide11Fine
import Slide11Cell172
import Slide11Cell173
import Slide11Cell174
import Slide11Cell175
import Slide11Cell176
import Slide11Cell177
import Slide11Cell178
import Slide11Cell179
import Slide11Cell180

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_172 : slide11FineOK slide11Stored172 (-4614492) (-4052103) (424027) 14511740 [(18, 15641598), (19, 15960363), (20, 16363733), (28, 18469103), (35, 21803605)] = true := by decide +kernel

theorem slide11_fine_173 : slide11FineOK slide11Stored173 (-5304874) (-4614492) (489005) 14845668 [(18, 15985657), (19, 16262781), (20, 16847535), (30, 20529059), (37, 21951577)] = true := by decide +kernel

theorem slide11_fine_174 : slide11FineOK slide11Stored174 (-6146360) (-5304874) (569101) 15257267 [(18, 16340905), (19, 16869925), (25, 19186273), (35, 22135288)] = true := by decide +kernel

theorem slide11_fine_175 : slide11FineOK slide11Stored175 (-7194936) (-6146360) (670533) 15775098 [(18, 16784624), (19, 17613301), (30, 21886632), (37, 22370011)] = true := by decide +kernel

theorem slide11_fine_176 : slide11FineOK slide11Stored176 (-8530696) (-7194936) (802878) 16445317 [(18, 17354234), (19, 18508066), (31, 22679750)] = true := by decide +kernel

theorem slide11_fine_177 : slide11FineOK slide11Stored177 (-10265675) (-8530696) (981226) 17120437 [(17, 17681113), (18, 18106969), (19, 19725561), (32, 23103365)] = true := by decide +kernel

theorem slide11_fine_178 : slide11FineOK slide11Stored178 (-12525922) (-10265675) (1227488) 17756245 [(16, 18656978), (17, 18825291), (18, 19267852), (20, 22342380), (35, 23699947)] = true := by decide +kernel

theorem slide11_fine_179 : slide11FineOK slide11Stored179 (-15319723) (-12525922) (1560762) 18745028 [(15, 19636321), (16, 19988373), (17, 21084294), (28, 24528651)] = true := by decide +kernel

theorem slide11_fine_180 : slide11FineOK slide11Stored180 (-18552399) (-15319723) (2001758) 19927176 [(14, 21093090), (15, 21461471), (16, 22651402), (24, 25662339)] = true := by decide +kernel

end Selection
