import Wr9Data
import Wr9Bern

namespace Selection
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem wr9_quad : wr9Test 0 400 (wr9Scale (-1) wr9P12) = true := by decide +kernel

theorem wr9_lead0 : wr9Test 400 700 wr9P21 = true := by decide +kernel

theorem wr9_lead1 : wr9Test 700 850 wr9P21 = true := by decide +kernel

theorem wr9_lead2 : wr9Test 850 1000 wr9P21 = true := by decide +kernel

theorem wr9_base0 : wr9Test 0 500 wr9Base = true := by decide +kernel

theorem wr9_base1 : wr9Test 500 750 wr9Base = true := by decide +kernel

theorem wr9_base2 : wr9Test 750 875 wr9Base = true := by decide +kernel

theorem wr9_base3 : wr9Test 875 1000 wr9Base = true := by decide +kernel

theorem wr9_base_id :
    wr9Check (wr9Add wr9P20 (wr9Mul wr9P21 [0,1])) (wr9Mul wr9Base [0,0,1]) = true := by
  decide +kernel

end Selection
