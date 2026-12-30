import Arc10Point

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

theorem arc10_p01 : Arc10Point 0.9 1.34 2.39 (-1.152) := by
  have ht : Arc10Check 900 1340 2390 (-1152) := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p02 : Arc10Point 1.34 1.78 3.36 0.102 := by
  have ht : Arc10Check 1340 1780 3360 102 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p03 : Arc10Point 1.34 1.78 3.8 (-0.249) := by
  have ht : Arc10Check 1340 1780 3800 (-249) := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p04 : Arc10Point 1.78 2.18 4.68 0.73 := by
  have ht : Arc10Check 1780 2180 4680 730 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p05 : Arc10Point 1.78 2.18 5.14 0.388 := by
  have ht : Arc10Check 1780 2180 5140 388 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p06 : Arc10Point 2.18 2.54 5.9 1.213 := by
  have ht : Arc10Check 2180 2540 5900 1213 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p07 : Arc10Point 2.18 2.54 6.32 0.879 := by
  have ht : Arc10Check 2180 2540 6320 879 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p08 : Arc10Point 2.54 2.86 7.01 1.607 := by
  have ht : Arc10Check 2540 2860 7010 1607 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p09 : Arc10Point 2.54 2.86 7.39 1.269 := by
  have ht : Arc10Check 2540 2860 7390 1269 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p10 : Arc10Point 2.86 3.15 8.01 1.945 := by
  have ht : Arc10Check 2860 3150 8010 1945 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p11 : Arc10Point 2.86 3.15 8.35 1.598 := by
  have ht : Arc10Check 2860 3150 8350 1598 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p12 : Arc10Point 3.15 3.42 8.93 2.238 := by
  have ht : Arc10Check 3150 3420 8930 2238 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p13 : Arc10Point 3.15 3.42 9.23 1.894 := by
  have ht : Arc10Check 3150 3420 9230 1894 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p14 : Arc10Point 3.42 3.66 9.75 2.544 := by
  have ht : Arc10Check 3420 3660 9750 2544 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p15 : Arc10Point 3.42 3.66 10.03 2.164 := by
  have ht : Arc10Check 3420 3660 10030 2164 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p16 : Arc10Point 3.66 3.88 10.5 2.774 := by
  have ht : Arc10Check 3660 3880 10500 2774 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p17 : Arc10Point 3.66 3.88 10.76 2.396 := by
  have ht : Arc10Check 3660 3880 10760 2396 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p18 : Arc10Point 3.88 4.09 11.18 3.033 := by
  have ht : Arc10Check 3880 4090 11180 3033 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p19 : Arc10Point 3.88 4.09 11.42 2.633 := by
  have ht : Arc10Check 3880 4090 11420 2633 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p20 : Arc10Point 4.09 4.29 11.83 3.264 := by
  have ht : Arc10Check 4090 4290 11830 3264 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p21 : Arc10Point 4.09 4.29 12.05 2.858 := by
  have ht : Arc10Check 4090 4290 12050 2858 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p22 : Arc10Point 4.29 4.47 12.42 3.54 := by
  have ht : Arc10Check 4290 4470 12420 3540 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p23 : Arc10Point 4.29 4.47 12.64 3.06 := by
  have ht : Arc10Check 4290 4470 12640 3060 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p24 : Arc10Point 4.47 4.64 12.98 3.679 := by
  have ht : Arc10Check 4470 4640 12980 3679 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p25 : Arc10Point 4.47 4.64 13.18 3.248 := by
  have ht : Arc10Check 4470 4640 13180 3248 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p26 : Arc10Point 4.64 4.79 13.48 3.874 := by
  have ht : Arc10Check 4640 4790 13480 3874 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p27 : Arc10Point 4.64 4.79 13.68 3.411 := by
  have ht : Arc10Check 4640 4790 13680 3411 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p28 : Arc10Point 4.79 4.93 13.94 3.995 := by
  have ht : Arc10Check 4790 4930 13940 3995 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p29 : Arc10Point 4.79 4.93 14.12 3.575 := by
  have ht : Arc10Check 4790 4930 14120 3575 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p30 : Arc10Point 4.93 5 14.27 4.132 := by
  have ht : Arc10Check 4930 5000 14270 4132 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

theorem arc10_p31 : Arc10Point 4.93 5 14.43 3.714 := by
  have ht : Arc10Check 4930 5000 14430 3714 := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

end Selection
