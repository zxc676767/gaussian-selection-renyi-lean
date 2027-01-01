import Bound17Grid
import Grid17Check000
import Grid17Check001
import Grid17Check002
import Grid17Check003
import Grid17Check004
import Grid17Check005
import Grid17Check006
import Grid17Check007
import Grid17Check008
import Grid17Check009
import Grid17Check010
import Grid17Check011
import Grid17Check012
import Grid17Check013
import Grid17Check014
import Grid17Check015
import Grid17Check016
import Grid17Check017
import Grid17Check018
import Grid17Check019
import Grid17Check020
import Grid17Check021
import Grid17Check022
import Grid17Check023
import Grid17Check024
import Grid17Check025
import Grid17Check026
import Grid17Check027
import Grid17Check028
import Grid17Check029
import Grid17Check030
import Grid17Check031
import Grid17Check032
import Grid17Check033
import Grid17Check034
import Grid17Check035
import Grid17Check036
import Grid17Check037
import Grid17Check038
import Grid17Check039
import Grid17Check040
import Grid17Check041
import Grid17Check042
import Grid17Check043
import Grid17Check044
import Grid17Check045
import Grid17Check046
import Grid17Check047
import Grid17Check048
import Grid17Check049
import Grid17Check050
import Grid17Check051
import Grid17Check052
import Grid17Check053
import Grid17Check054
import Grid17Check055
import Grid17Check056
import Grid17Check057
import Grid17Check058
import Grid17Check059
import Grid17Check060
import Grid17Check061
import Grid17Check062
import Grid17Check063
import Grid17Check064
import Grid17Check065
import Grid17Check066
import Grid17Check067
import Grid17Check068
import Grid17Check069
import Grid17Check070
import Grid17Check071
import Grid17Check072
import Grid17Check073
import Grid17Check074
import Grid17Check075
import Grid17Check076
import Grid17Check077
import Grid17Check078
import Grid17Check079
import Grid17Check080
import Grid17Check081
import Grid17Check082
import Grid17Check083
import Grid17Check084
import Grid17Check085
import Grid17Check086
import Grid17Check087
import Grid17Check088
import Grid17Check089
import Grid17Check090
import Grid17Check091
import Grid17Check092
import Grid17Check093
import Grid17Check094
import Grid17Check095
import Grid17Check096
import Grid17Check097
import Grid17Check098
import Grid17Check099
import Grid17Check100
import Grid17Check101
import Grid17Check102
import Grid17Check103
import Grid17Check104
import Grid17Check105
import Grid17Check106
import Grid17Check107
import Grid17Check108
import Grid17Check109
import Grid17Check110
import Grid17Check111
import Grid17Check112
import Grid17Check113
import Grid17Check114

namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def grid17Vector : ℕ → List Bound17Triple
  | 0 => grid17values000
  | 1 => grid17values001
  | 2 => grid17values002
  | 3 => grid17values003
  | 4 => grid17values004
  | 5 => grid17values005
  | 6 => grid17values006
  | 7 => grid17values007
  | 8 => grid17values008
  | 9 => grid17values009
  | 10 => grid17values010
  | 11 => grid17values011
  | 12 => grid17values012
  | 13 => grid17values013
  | 14 => grid17values014
  | 15 => grid17values015
  | 16 => grid17values016
  | 17 => grid17values017
  | 18 => grid17values018
  | 19 => grid17values019
  | 20 => grid17values020
  | 21 => grid17values021
  | 22 => grid17values022
  | 23 => grid17values023
  | 24 => grid17values024
  | 25 => grid17values025
  | 26 => grid17values026
  | 27 => grid17values027
  | 28 => grid17values028
  | 29 => grid17values029
  | 30 => grid17values030
  | 31 => grid17values031
  | 32 => grid17values032
  | 33 => grid17values033
  | 34 => grid17values034
  | 35 => grid17values035
  | 36 => grid17values036
  | 37 => grid17values037
  | 38 => grid17values038
  | 39 => grid17values039
  | 40 => grid17values040
  | 41 => grid17values041
  | 42 => grid17values042
  | 43 => grid17values043
  | 44 => grid17values044
  | 45 => grid17values045
  | 46 => grid17values046
  | 47 => grid17values047
  | 48 => grid17values048
  | 49 => grid17values049
  | 50 => grid17values050
  | 51 => grid17values051
  | 52 => grid17values052
  | 53 => grid17values053
  | 54 => grid17values054
  | 55 => grid17values055
  | 56 => grid17values056
  | 57 => grid17values057
  | 58 => grid17values058
  | 59 => grid17values059
  | 60 => grid17values060
  | 61 => grid17values061
  | 62 => grid17values062
  | 63 => grid17values063
  | 64 => grid17values064
  | 65 => grid17values065
  | 66 => grid17values066
  | 67 => grid17values067
  | 68 => grid17values068
  | 69 => grid17values069
  | 70 => grid17values070
  | 71 => grid17values071
  | 72 => grid17values072
  | 73 => grid17values073
  | 74 => grid17values074
  | 75 => grid17values075
  | 76 => grid17values076
  | 77 => grid17values077
  | 78 => grid17values078
  | 79 => grid17values079
  | 80 => grid17values080
  | 81 => grid17values081
  | 82 => grid17values082
  | 83 => grid17values083
  | 84 => grid17values084
  | 85 => grid17values085
  | 86 => grid17values086
  | 87 => grid17values087
  | 88 => grid17values088
  | 89 => grid17values089
  | 90 => grid17values090
  | 91 => grid17values091
  | 92 => grid17values092
  | 93 => grid17values093
  | 94 => grid17values094
  | 95 => grid17values095
  | 96 => grid17values096
  | 97 => grid17values097
  | 98 => grid17values098
  | 99 => grid17values099
  | 100 => grid17values100
  | 101 => grid17values101
  | 102 => grid17values102
  | 103 => grid17values103
  | 104 => grid17values104
  | 105 => grid17values105
  | 106 => grid17values106
  | 107 => grid17values107
  | 108 => grid17values108
  | 109 => grid17values109
  | 110 => grid17values110
  | 111 => grid17values111
  | 112 => grid17values112
  | 113 => grid17values113
  | 114 => grid17values114
  | _ => []

theorem grid17_rows : Bound17Rows grid17Vector := by
  intro i hi
  interval_cases i
  · exact ⟨grid17roots000,grid17_pass_000⟩
  · exact ⟨grid17roots001,grid17_pass_001⟩
  · exact ⟨grid17roots002,grid17_pass_002⟩
  · exact ⟨grid17roots003,grid17_pass_003⟩
  · exact ⟨grid17roots004,grid17_pass_004⟩
  · exact ⟨grid17roots005,grid17_pass_005⟩
  · exact ⟨grid17roots006,grid17_pass_006⟩
  · exact ⟨grid17roots007,grid17_pass_007⟩
  · exact ⟨grid17roots008,grid17_pass_008⟩
  · exact ⟨grid17roots009,grid17_pass_009⟩
  · exact ⟨grid17roots010,grid17_pass_010⟩
  · exact ⟨grid17roots011,grid17_pass_011⟩
  · exact ⟨grid17roots012,grid17_pass_012⟩
  · exact ⟨grid17roots013,grid17_pass_013⟩
  · exact ⟨grid17roots014,grid17_pass_014⟩
  · exact ⟨grid17roots015,grid17_pass_015⟩
  · exact ⟨grid17roots016,grid17_pass_016⟩
  · exact ⟨grid17roots017,grid17_pass_017⟩
  · exact ⟨grid17roots018,grid17_pass_018⟩
  · exact ⟨grid17roots019,grid17_pass_019⟩
  · exact ⟨grid17roots020,grid17_pass_020⟩
  · exact ⟨grid17roots021,grid17_pass_021⟩
  · exact ⟨grid17roots022,grid17_pass_022⟩
  · exact ⟨grid17roots023,grid17_pass_023⟩
  · exact ⟨grid17roots024,grid17_pass_024⟩
  · exact ⟨grid17roots025,grid17_pass_025⟩
  · exact ⟨grid17roots026,grid17_pass_026⟩
  · exact ⟨grid17roots027,grid17_pass_027⟩
  · exact ⟨grid17roots028,grid17_pass_028⟩
  · exact ⟨grid17roots029,grid17_pass_029⟩
  · exact ⟨grid17roots030,grid17_pass_030⟩
  · exact ⟨grid17roots031,grid17_pass_031⟩
  · exact ⟨grid17roots032,grid17_pass_032⟩
  · exact ⟨grid17roots033,grid17_pass_033⟩
  · exact ⟨grid17roots034,grid17_pass_034⟩
  · exact ⟨grid17roots035,grid17_pass_035⟩
  · exact ⟨grid17roots036,grid17_pass_036⟩
  · exact ⟨grid17roots037,grid17_pass_037⟩
  · exact ⟨grid17roots038,grid17_pass_038⟩
  · exact ⟨grid17roots039,grid17_pass_039⟩
  · exact ⟨grid17roots040,grid17_pass_040⟩
  · exact ⟨grid17roots041,grid17_pass_041⟩
  · exact ⟨grid17roots042,grid17_pass_042⟩
  · exact ⟨grid17roots043,grid17_pass_043⟩
  · exact ⟨grid17roots044,grid17_pass_044⟩
  · exact ⟨grid17roots045,grid17_pass_045⟩
  · exact ⟨grid17roots046,grid17_pass_046⟩
  · exact ⟨grid17roots047,grid17_pass_047⟩
  · exact ⟨grid17roots048,grid17_pass_048⟩
  · exact ⟨grid17roots049,grid17_pass_049⟩
  · exact ⟨grid17roots050,grid17_pass_050⟩
  · exact ⟨grid17roots051,grid17_pass_051⟩
  · exact ⟨grid17roots052,grid17_pass_052⟩
  · exact ⟨grid17roots053,grid17_pass_053⟩
  · exact ⟨grid17roots054,grid17_pass_054⟩
  · exact ⟨grid17roots055,grid17_pass_055⟩
  · exact ⟨grid17roots056,grid17_pass_056⟩
  · exact ⟨grid17roots057,grid17_pass_057⟩
  · exact ⟨grid17roots058,grid17_pass_058⟩
  · exact ⟨grid17roots059,grid17_pass_059⟩
  · exact ⟨grid17roots060,grid17_pass_060⟩
  · exact ⟨grid17roots061,grid17_pass_061⟩
  · exact ⟨grid17roots062,grid17_pass_062⟩
  · exact ⟨grid17roots063,grid17_pass_063⟩
  · exact ⟨grid17roots064,grid17_pass_064⟩
  · exact ⟨grid17roots065,grid17_pass_065⟩
  · exact ⟨grid17roots066,grid17_pass_066⟩
  · exact ⟨grid17roots067,grid17_pass_067⟩
  · exact ⟨grid17roots068,grid17_pass_068⟩
  · exact ⟨grid17roots069,grid17_pass_069⟩
  · exact ⟨grid17roots070,grid17_pass_070⟩
  · exact ⟨grid17roots071,grid17_pass_071⟩
  · exact ⟨grid17roots072,grid17_pass_072⟩
  · exact ⟨grid17roots073,grid17_pass_073⟩
  · exact ⟨grid17roots074,grid17_pass_074⟩
  · exact ⟨grid17roots075,grid17_pass_075⟩
  · exact ⟨grid17roots076,grid17_pass_076⟩
  · exact ⟨grid17roots077,grid17_pass_077⟩
  · exact ⟨grid17roots078,grid17_pass_078⟩
  · exact ⟨grid17roots079,grid17_pass_079⟩
  · exact ⟨grid17roots080,grid17_pass_080⟩
  · exact ⟨grid17roots081,grid17_pass_081⟩
  · exact ⟨grid17roots082,grid17_pass_082⟩
  · exact ⟨grid17roots083,grid17_pass_083⟩
  · exact ⟨grid17roots084,grid17_pass_084⟩
  · exact ⟨grid17roots085,grid17_pass_085⟩
  · exact ⟨grid17roots086,grid17_pass_086⟩
  · exact ⟨grid17roots087,grid17_pass_087⟩
  · exact ⟨grid17roots088,grid17_pass_088⟩
  · exact ⟨grid17roots089,grid17_pass_089⟩
  · exact ⟨grid17roots090,grid17_pass_090⟩
  · exact ⟨grid17roots091,grid17_pass_091⟩
  · exact ⟨grid17roots092,grid17_pass_092⟩
  · exact ⟨grid17roots093,grid17_pass_093⟩
  · exact ⟨grid17roots094,grid17_pass_094⟩
  · exact ⟨grid17roots095,grid17_pass_095⟩
  · exact ⟨grid17roots096,grid17_pass_096⟩
  · exact ⟨grid17roots097,grid17_pass_097⟩
  · exact ⟨grid17roots098,grid17_pass_098⟩
  · exact ⟨grid17roots099,grid17_pass_099⟩
  · exact ⟨grid17roots100,grid17_pass_100⟩
  · exact ⟨grid17roots101,grid17_pass_101⟩
  · exact ⟨grid17roots102,grid17_pass_102⟩
  · exact ⟨grid17roots103,grid17_pass_103⟩
  · exact ⟨grid17roots104,grid17_pass_104⟩
  · exact ⟨grid17roots105,grid17_pass_105⟩
  · exact ⟨grid17roots106,grid17_pass_106⟩
  · exact ⟨grid17roots107,grid17_pass_107⟩
  · exact ⟨grid17roots108,grid17_pass_108⟩
  · exact ⟨grid17roots109,grid17_pass_109⟩
  · exact ⟨grid17roots110,grid17_pass_110⟩
  · exact ⟨grid17roots111,grid17_pass_111⟩
  · exact ⟨grid17roots112,grid17_pass_112⟩
  · exact ⟨grid17roots113,grid17_pass_113⟩
  · exact ⟨grid17roots114,grid17_pass_114⟩

theorem grid17_rounding (hs : Bound17Values grid17Vector) : D17Rounding :=
  bound17_rounding grid17_rows hs

theorem grid17_interval (hs : Bound17Values grid17Vector) {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (h : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  bound17_interval grid17_rows hs hx hy h ht

end Selection
