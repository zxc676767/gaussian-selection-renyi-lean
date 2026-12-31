import Slide11Fine
import Slide11Cell37
import Slide11Cell38
import Slide11Cell39
import Slide11Cell40
import Slide11Cell41
import Slide11Cell42
import Slide11Cell43
import Slide11Cell44
import Slide11Cell45

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_37 : slide11FineOK slide11Stored37 (1419697) (1449306) (-129311) 12841839 [(21, 13637479), (26, 13780947), (27, 13838397), (28, 13935984), (29, 14382300), (32, 17003805), (37, 20582225)] = true := by decide +kernel

theorem slide11_fine_38 : slide11FineOK slide11Stored38 (1391378) (1419697) (-126727) 12857407 [(21, 13654254), (26, 13797177), (27, 13852076), (28, 13952657), (29, 14400191), (32, 17025484), (37, 20587768)] = true := by decide +kernel

theorem slide11_fine_39 : slide11FineOK slide11Stored39 (1364240) (1391378) (-124251) 12872323 [(21, 13670349), (26, 13812597), (27, 13865221), (28, 13968676), (29, 14417323), (32, 17046245), (37, 20593080)] = true := by decide +kernel

theorem slide11_fine_40 : slide11FineOK slide11Stored40 (1338173) (1364240) (-121873) 12886651 [(21, 13685871), (26, 13827346), (27, 13877818), (28, 13984040), (29, 14433744), (32, 17066159), (37, 20598183)] = true := by decide +kernel

theorem slide11_fine_41 : slide11FineOK slide11Stored41 (1313090) (1338173) (-119585) 12900436 [(21, 13700838), (26, 13841379), (27, 13890003), (28, 14036172), (30, 14865508), (34, 18587477), (38, 20603095)] = true := by decide +kernel

theorem slide11_fine_42 : slide11FineOK slide11Stored42 (1288938) (1313090) (-117382) 12913704 [(21, 13715192), (26, 13854468), (27, 13902101), (28, 14050576), (30, 14881344), (34, 18607572), (38, 20607825)] = true := by decide +kernel

theorem slide11_fine_43 : slide11FineOK slide11Stored43 (1265758) (1288938) (-115268) 12926406 [(21, 13728508), (26, 13865743), (27, 13915144), (28, 14064963), (30, 14896699), (34, 18626962), (38, 20612364)] = true := by decide +kernel

theorem slide11_fine_44 : slide11FineOK slide11Stored44 (1243477) (1265758) (-113236) 12938613 [(21, 13741277), (26, 13876509), (27, 13927805), (28, 14078752), (30, 14911449), (34, 18645589), (38, 20616729)] = true := by decide +kernel

theorem slide11_fine_45 : slide11FineOK slide11Stored45 (1222027) (1243477) (-111280) 12950363 [(21, 13713273), (25, 13814197), (26, 13886823), (27, 13940087), (28, 14091994), (30, 14925639), (34, 18663510), (38, 20620932)] = true := by decide +kernel

end Selection
