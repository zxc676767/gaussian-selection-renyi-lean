import Slide11Fine
import Slide11Cell19
import Slide11Cell20
import Slide11Cell21
import Slide11Cell22
import Slide11Cell23
import Slide11Cell24
import Slide11Cell25
import Slide11Cell26
import Slide11Cell27

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_19 : slide11FineOK slide11Stored19 (2329455) (2428325) (-212505) 12484038 [(22, 13268397), (28, 13475155), (29, 13627517), (30, 14018027), (32, 15863178), (36, 20404591)] = true := by decide +kernel

theorem slide11_fine_20 : slide11FineOK slide11Stored20 (2240585) (2329455) (-204360) 12534187 [(22, 13320777), (28, 13519414), (29, 13681947), (30, 14076333), (32, 15931161), (36, 20421913)] = true := by decide +kernel

theorem slide11_fine_21 : slide11FineOK slide11Stored21 (2160097) (2240585) (-196987) 12579563 [(22, 13367971), (28, 13559341), (29, 13812339), (31, 15009824), (35, 20437606)] = true := by decide +kernel

theorem slide11_fine_22 : slide11FineOK slide11Stored22 (2086704) (2160097) (-190267) 12620910 [(22, 13410794), (28, 13595624), (29, 13857324), (31, 15061522), (35, 20451920)] = true := by decide +kernel

theorem slide11_fine_23 : slide11FineOK slide11Stored23 (2019368) (2086704) (-184104) 12658830 [(22, 13449904), (28, 13628810), (29, 13898545), (31, 15108802), (35, 20465056)] = true := by decide +kernel

theorem slide11_fine_24 : slide11FineOK slide11Stored24 (1957242) (2019368) (-178420) 12693807 [(22, 13485825), (28, 13659348), (29, 13936533), (31, 15152300), (35, 20477179)] = true := by decide +kernel

theorem slide11_fine_25 : slide11FineOK slide11Stored25 (1899624) (1957242) (-173150) 12726247 [(22, 13449706), (27, 13581409), (28, 13687588), (29, 13971713), (31, 15192533), (35, 20488426)] = true := by decide +kernel

theorem slide11_fine_26 : slide11FineOK slide11Stored26 (1845936) (1899624) (-168241) 12756476 [(22, 13481719), (27, 13612484), (28, 13713855), (29, 14004469), (31, 15229936), (35, 20498907)] = true := by decide +kernel

theorem slide11_fine_27 : slide11FineOK slide11Stored27 (1795692) (1845936) (-163648) 12784773 [(22, 13511764), (27, 13641314), (28, 13738394), (29, 14035095), (31, 15264867), (35, 20508720)] = true := by decide +kernel

end Selection
