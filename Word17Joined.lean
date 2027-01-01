import Grid17Joined
import Word17Connect
import Word17Check000
import Word17Check001
import Word17Check002
import Word17Check003
import Word17Check004
import Word17Check005
import Word17Check006
import Word17Check007
import Word17Check008
import Word17Check009
import Word17Check010
import Word17Check011
import Word17Check012
import Word17Check013
import Word17Check014
import Word17Check015
import Word17Check016
import Word17Check017
import Word17Check018
import Word17Check019
import Word17Check020
import Word17Check021
import Word17Check022
import Word17Check023
import Word17Check024
import Word17Check025
import Word17Check026
import Word17Check027
import Word17Check028
import Word17Check029
import Word17Check030
import Word17Check031
import Word17Check032
import Word17Check033
import Word17Check034
import Word17Check035
import Word17Check036
import Word17Check037
import Word17Check038
import Word17Check039
import Word17Check040
import Word17Check041
import Word17Check042
import Word17Check043
import Word17Check044
import Word17Check045
import Word17Check046
import Word17Check047
import Word17Check048
import Word17Check049
import Word17Check050
import Word17Check051
import Word17Check052
import Word17Check053
import Word17Check054
import Word17Check055
import Word17Check056
import Word17Check057
import Word17Check058
import Word17Check059
import Word17Check060
import Word17Check061
import Word17Check062
import Word17Check063
import Word17Check064
import Word17Check065
import Word17Check066
import Word17Check067
import Word17Check068
import Word17Check069
import Word17Check070
import Word17Check071
import Word17Check072
import Word17Check073
import Word17Check074
import Word17Check075
import Word17Check076
import Word17Check077
import Word17Check078
import Word17Check079
import Word17Check080
import Word17Check081
import Word17Check082
import Word17Check083
import Word17Check084
import Word17Check085
import Word17Check086
import Word17Check087
import Word17Check088
import Word17Check089
import Word17Check090
import Word17Check091
import Word17Check092
import Word17Check093
import Word17Check094
import Word17Check095
import Word17Check096
import Word17Check097
import Word17Check098
import Word17Check099
import Word17Check100
import Word17Check101
import Word17Check102
import Word17Check103
import Word17Check104
import Word17Check105
import Word17Check106
import Word17Check107
import Word17Check108
import Word17Check109
import Word17Check110
import Word17Check111
import Word17Check112
import Word17Check113
import Word17Check114

noncomputable section
namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem word17_rows : Word17Rows word17Data grid17Vector := by
  intro i hi
  interval_cases i
  · exact word17_pass_000
  · exact word17_pass_001
  · exact word17_pass_002
  · exact word17_pass_003
  · exact word17_pass_004
  · exact word17_pass_005
  · exact word17_pass_006
  · exact word17_pass_007
  · exact word17_pass_008
  · exact word17_pass_009
  · exact word17_pass_010
  · exact word17_pass_011
  · exact word17_pass_012
  · exact word17_pass_013
  · exact word17_pass_014
  · exact word17_pass_015
  · exact word17_pass_016
  · exact word17_pass_017
  · exact word17_pass_018
  · exact word17_pass_019
  · exact word17_pass_020
  · exact word17_pass_021
  · exact word17_pass_022
  · exact word17_pass_023
  · exact word17_pass_024
  · exact word17_pass_025
  · exact word17_pass_026
  · exact word17_pass_027
  · exact word17_pass_028
  · exact word17_pass_029
  · exact word17_pass_030
  · exact word17_pass_031
  · exact word17_pass_032
  · exact word17_pass_033
  · exact word17_pass_034
  · exact word17_pass_035
  · exact word17_pass_036
  · exact word17_pass_037
  · exact word17_pass_038
  · exact word17_pass_039
  · exact word17_pass_040
  · exact word17_pass_041
  · exact word17_pass_042
  · exact word17_pass_043
  · exact word17_pass_044
  · exact word17_pass_045
  · exact word17_pass_046
  · exact word17_pass_047
  · exact word17_pass_048
  · exact word17_pass_049
  · exact word17_pass_050
  · exact word17_pass_051
  · exact word17_pass_052
  · exact word17_pass_053
  · exact word17_pass_054
  · exact word17_pass_055
  · exact word17_pass_056
  · exact word17_pass_057
  · exact word17_pass_058
  · exact word17_pass_059
  · exact word17_pass_060
  · exact word17_pass_061
  · exact word17_pass_062
  · exact word17_pass_063
  · exact word17_pass_064
  · exact word17_pass_065
  · exact word17_pass_066
  · exact word17_pass_067
  · exact word17_pass_068
  · exact word17_pass_069
  · exact word17_pass_070
  · exact word17_pass_071
  · exact word17_pass_072
  · exact word17_pass_073
  · exact word17_pass_074
  · exact word17_pass_075
  · exact word17_pass_076
  · exact word17_pass_077
  · exact word17_pass_078
  · exact word17_pass_079
  · exact word17_pass_080
  · exact word17_pass_081
  · exact word17_pass_082
  · exact word17_pass_083
  · exact word17_pass_084
  · exact word17_pass_085
  · exact word17_pass_086
  · exact word17_pass_087
  · exact word17_pass_088
  · exact word17_pass_089
  · exact word17_pass_090
  · exact word17_pass_091
  · exact word17_pass_092
  · exact word17_pass_093
  · exact word17_pass_094
  · exact word17_pass_095
  · exact word17_pass_096
  · exact word17_pass_097
  · exact word17_pass_098
  · exact word17_pass_099
  · exact word17_pass_100
  · exact word17_pass_101
  · exact word17_pass_102
  · exact word17_pass_103
  · exact word17_pass_104
  · exact word17_pass_105
  · exact word17_pass_106
  · exact word17_pass_107
  · exact word17_pass_108
  · exact word17_pass_109
  · exact word17_pass_110
  · exact word17_pass_111
  · exact word17_pass_112
  · exact word17_pass_113
  · exact word17_pass_114

variable {w : Dot17Vector} {F : ℤ → Dot17Vector}

theorem word17_grid_closed (hb : Word17Binding word17Data w F) (hw : Dot17Weights w)
    (hf : Dot17Columns F) : D17Rounding :=
  word17_rounding grid17_rows word17_rows hb hw hf

theorem word17_grid_positive (hb : Word17Binding word17Data w F) (hw : Dot17Weights w)
    (hf : Dot17Columns F) {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (h : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) : 0 < d16Kernel x y t :=
  d17_interval (word17_grid_closed hb hw hf) hx hy h ht

end Selection
