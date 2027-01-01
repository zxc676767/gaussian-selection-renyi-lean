import Fx17Eight

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def fx17samplew0024 : List ℕ := [
  683725332742,1566840890652,2393555956877,3134021494937,
  3764930276736,4269670649024,4638900691765,4870580757881,
  4969458884214,4946100232368,4815593600541,4596086201992,
  4307295771053,3969130088932,3600513238640,3218481130645,
  2837571734186,2469502643527,2123103234699,1804452195081,
  1517163592871,1262764700633,1041114603058,850822059530,
  689632129552,554762040369,443176503971,351800497081,
  277673160399,218050039355,170462676343,132744975394,
  103035213952,79761452852,61616703144,47528773641,
  36628394280,28218069990,21743200317,16766299620,
  12944648805,10011369768,7759702823,6030152402,
  4700118727,3675630089,2884814281,2272786094,
  1797671925,1427536919,1138021478,910530704,
  730851871,588101252,473923163,381881317,
  306996308,245393748,194035954,150516463,
  112901584,79607049,49301849,20860397]

theorem fx17_sub_w0024_0 : fx17WBlock 24 fx17samplew0024 0 = true := by decide +kernel
theorem fx17_sub_w0024_1 : fx17WBlock 24 fx17samplew0024 1 = true := by decide +kernel
theorem fx17_sub_w0024_2 : fx17WBlock 24 fx17samplew0024 2 = true := by decide +kernel
theorem fx17_sub_w0024_3 : fx17WBlock 24 fx17samplew0024 3 = true := by decide +kernel
theorem fx17_sub_w0024_4 : fx17WBlock 24 fx17samplew0024 4 = true := by decide +kernel
theorem fx17_sub_w0024_5 : fx17WBlock 24 fx17samplew0024 5 = true := by decide +kernel
theorem fx17_sub_w0024_6 : fx17WBlock 24 fx17samplew0024 6 = true := by decide +kernel
theorem fx17_sub_w0024_7 : fx17WBlock 24 fx17samplew0024 7 = true := by decide +kernel

theorem fx17_pass_w0024 : fx17WRow 24 fx17samplew0024 = true :=
  fx17_eight (fx17WBlock 24 fx17samplew0024)
    fx17_sub_w0024_0 fx17_sub_w0024_1 fx17_sub_w0024_2 fx17_sub_w0024_3
    fx17_sub_w0024_4 fx17_sub_w0024_5 fx17_sub_w0024_6 fx17_sub_w0024_7

def fx17samplew0025 : List ℕ := [
  20702844,47372201,72173050,94135025,
  112515659,126809369,136764556,142379986,
  143881174,141680912,136329470,128460512,
  118738355,107811243,96273842,84640658,
  73330600,62661732,52854452,44040896,
  36278275,29564081,23851423,19063242,
  15104596,11872626,9264113,7180812,
  5532844,4240532,3235046,2458209,
  1861759,1406310,1060169,798151,
  600464,451700,339968,256156,
  193329,146234,110913,84392,
  64445,49411,38048,29433,
  22877,17868,14022,11055,
  8752,6953,5538,4415,
  3515,2786,2187,1686,
  1258,884,546,231]

theorem fx17_sub_w0025_0 : fx17WBlock 25 fx17samplew0025 0 = true := by decide +kernel
theorem fx17_sub_w0025_1 : fx17WBlock 25 fx17samplew0025 1 = true := by decide +kernel
theorem fx17_sub_w0025_2 : fx17WBlock 25 fx17samplew0025 2 = true := by decide +kernel
theorem fx17_sub_w0025_3 : fx17WBlock 25 fx17samplew0025 3 = true := by decide +kernel
theorem fx17_sub_w0025_4 : fx17WBlock 25 fx17samplew0025 4 = true := by decide +kernel
theorem fx17_sub_w0025_5 : fx17WBlock 25 fx17samplew0025 5 = true := by decide +kernel
theorem fx17_sub_w0025_6 : fx17WBlock 25 fx17samplew0025 6 = true := by decide +kernel
theorem fx17_sub_w0025_7 : fx17WBlock 25 fx17samplew0025 7 = true := by decide +kernel

theorem fx17_pass_w0025 : fx17WRow 25 fx17samplew0025 = true :=
  fx17_eight (fx17WBlock 25 fx17samplew0025)
    fx17_sub_w0025_0 fx17_sub_w0025_1 fx17_sub_w0025_2 fx17_sub_w0025_3
    fx17_sub_w0025_4 fx17_sub_w0025_5 fx17_sub_w0025_6 fx17_sub_w0025_7

def fx17samplew0026 : List ℕ := [
  229,523,794,1032,
  1227,1374,1471,1519,
  1520,1481,1408,1310,
  1194,1069,939,812,
  692,580,480,392,
  317,253,199,156,
  121,93,71,54,
  40,30,22,17,
  12,9,7,5,
  4,3,2,1,
  1,1,1,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0]

theorem fx17_sub_w0026_0 : fx17WBlock 26 fx17samplew0026 0 = true := by decide +kernel
theorem fx17_sub_w0026_1 : fx17WBlock 26 fx17samplew0026 1 = true := by decide +kernel
theorem fx17_sub_w0026_2 : fx17WBlock 26 fx17samplew0026 2 = true := by decide +kernel
theorem fx17_sub_w0026_3 : fx17WBlock 26 fx17samplew0026 3 = true := by decide +kernel
theorem fx17_sub_w0026_4 : fx17WBlock 26 fx17samplew0026 4 = true := by decide +kernel
theorem fx17_sub_w0026_5 : fx17WBlock 26 fx17samplew0026 5 = true := by decide +kernel
theorem fx17_sub_w0026_6 : fx17WBlock 26 fx17samplew0026 6 = true := by decide +kernel
theorem fx17_sub_w0026_7 : fx17WBlock 26 fx17samplew0026 7 = true := by decide +kernel

theorem fx17_pass_w0026 : fx17WRow 26 fx17samplew0026 = true :=
  fx17_eight (fx17WBlock 26 fx17samplew0026)
    fx17_sub_w0026_0 fx17_sub_w0026_1 fx17_sub_w0026_2 fx17_sub_w0026_3
    fx17_sub_w0026_4 fx17_sub_w0026_5 fx17_sub_w0026_6 fx17_sub_w0026_7

def fx17samplew0027 : List ℕ := [
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0]

theorem fx17_sub_w0027_0 : fx17WBlock 27 fx17samplew0027 0 = true := by decide +kernel
theorem fx17_sub_w0027_1 : fx17WBlock 27 fx17samplew0027 1 = true := by decide +kernel
theorem fx17_sub_w0027_2 : fx17WBlock 27 fx17samplew0027 2 = true := by decide +kernel
theorem fx17_sub_w0027_3 : fx17WBlock 27 fx17samplew0027 3 = true := by decide +kernel
theorem fx17_sub_w0027_4 : fx17WBlock 27 fx17samplew0027 4 = true := by decide +kernel
theorem fx17_sub_w0027_5 : fx17WBlock 27 fx17samplew0027 5 = true := by decide +kernel
theorem fx17_sub_w0027_6 : fx17WBlock 27 fx17samplew0027 6 = true := by decide +kernel
theorem fx17_sub_w0027_7 : fx17WBlock 27 fx17samplew0027 7 = true := by decide +kernel

theorem fx17_pass_w0027 : fx17WRow 27 fx17samplew0027 = true :=
  fx17_eight (fx17WBlock 27 fx17samplew0027)
    fx17_sub_w0027_0 fx17_sub_w0027_1 fx17_sub_w0027_2 fx17_sub_w0027_3
    fx17_sub_w0027_4 fx17_sub_w0027_5 fx17_sub_w0027_6 fx17_sub_w0027_7

end Selection
