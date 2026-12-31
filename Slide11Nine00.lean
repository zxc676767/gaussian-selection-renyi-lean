import Slide11Fine
import Slide11Cell01
import Slide11Cell04
import Slide11Cell02
import Slide11Cell05
import Slide11Cell03
import Slide11Cell06
import Slide11Cell07
import Slide11Cell08
import Slide11Cell09

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_1 : slide11FineOK slide11Stored01 (11630495) (30000000) (-1127787) 6047948 [(36, 6972151), (37, 7509353), (38, 8058137), (39, 8691932), (40, 9810415), (42, 12425623), (44, 18553372)] = true := by decide +kernel

theorem slide11_fine_2 : slide11FineOK slide11Stored04 (11615877) (11630495) (-779601) 9479576 [(31, 10222331), (32, 10622550), (33, 10843276), (34, 11153886), (35, 12366181), (37, 16349419), (41, 19235418)] = true := by decide +kernel

theorem slide11_fine_3 : slide11FineOK slide11Stored02 (8291892) (11615877) (-778930) 9485024 [(31, 10228205), (32, 10628569), (33, 10848937), (34, 11159333), (35, 12373449), (37, 16359712), (41, 19236759)] = true := by decide +kernel

theorem slide11_fine_4 : slide11FineOK slide11Stored05 (8269678) (8291892) (-616038) 10487150 [(30, 11193628), (31, 11585718), (32, 11900453), (33, 12558593), (35, 14659019), (38, 19565191)] = true := by decide +kernel

theorem slide11_fine_5 : slide11FineOK slide11Stored03 (6621587) (8269678) (-614830) 10496099 [(30, 11203285), (31, 11594162), (32, 11910709), (33, 12570294), (35, 14673111), (38, 19567648)] = true := by decide +kernel

theorem slide11_fine_6 : slide11FineOK slide11Stored06 (6597708) (6621587) (-517660) 11039496 [(29, 11908884), (31, 12243366), (32, 12765065), (34, 14378008), (37, 19766439)] = true := by decide +kernel

theorem slide11_fine_7 : slide11FineOK slide11Stored07 (5591182) (6597708) (-516139) 11050042 [(29, 11919803), (31, 12253113), (32, 12777403), (34, 14392574), (37, 19769567)] = true := by decide +kernel

theorem slide11_fine_8 : slide11FineOK slide11Stored08 (4888886) (5591182) (-449780) 11342999 [(28, 12063808), (30, 12403241), (31, 12692191), (32, 13534278), (35, 16994815), (39, 19906572)] = true := by decide +kernel

theorem slide11_fine_9 : slide11FineOK slide11Stored09 (4375036) (4888886) (-401626) 11663420 [(28, 12402347), (30, 12695071), (31, 13169395), (33, 15247608), (37, 20006613)] = true := by decide +kernel

end Selection
