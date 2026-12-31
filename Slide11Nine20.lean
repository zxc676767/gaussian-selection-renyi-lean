import Slide11Fine
import Slide11Cell181
import Slide11Cell182
import Slide11Cell183
import Slide11Cell184
import Slide11Cell185
import Slide11Cell186
import Slide11Cell187
import Slide11Cell188
import Slide11Cell189

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_fine_181 : slide11FineOK slide11Stored181 (-21863922) (-18552399) (2542655) 22536119 [(14, 23252385), (15, 24823384), (26, 27109159)] = true := by decide +kernel

theorem slide11_fine_182 : slide11FineOK slide11Stored182 (-24776291) (-21863922) (3128443) 23402941 [(12, 24999119), (13, 25439749), (15, 28743489)] = true := by decide +kernel

theorem slide11_fine_183 : slide11FineOK slide11Stored183 (-26929080) (-24776291) (3657285) 25960277 [(12, 26946199), (13, 29096577), (24, 30276420)] = true := by decide +kernel

theorem slide11_fine_184 : slide11FineOK slide11Stored184 (-28331470) (-26929080) (4061481) 27941535 [(12, 28437808), (13, 31483053)] = true := by decide +kernel

theorem slide11_fine_185 : slide11FineOK slide11Stored185 (-29154399) (-28331470) (4326146) 28473232 [(11, 29133219), (12, 29864449), (15, 32288894)] = true := by decide +kernel

theorem slide11_fine_186 : slide11FineOK slide11Stored186 (-29607441) (-29154399) (4481896) 29255666 [(11, 29704969), (12, 30998687), (18, 32768759)] = true := by decide +kernel

theorem slide11_fine_187 : slide11FineOK slide11Stored187 (-29848882) (-29607441) (4568078) 29689522 [(11, 30022029), (12, 31455392), (18, 33036048)] = true := by decide +kernel

theorem slide11_fine_188 : slide11FineOK slide11Stored188 (-29975309) (-29848882) (4614131) 29059088 [(10, 30021502), (11, 30191813), (12, 31699650), (18, 33179387)] = true := by decide +kernel

theorem slide11_fine_189 : slide11FineOK slide11Stored189 (-30000000) (-29975309) (4638254) 29181668 [(10, 30138784), (11, 30284359), (12, 31828037), (18, 33254610)] = true := by decide +kernel

end Selection
