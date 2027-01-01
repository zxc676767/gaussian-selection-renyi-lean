import Node12Data
import Mathlib.Tactic.IntervalCases

namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 12000

def node12Row : ℕ → List Node12Pair
  | 0 => node12row000
  | 1 => node12row001
  | 2 => node12row002
  | 3 => node12row003
  | 4 => node12row004
  | 5 => node12row005
  | 6 => node12row006
  | 7 => node12row007
  | 8 => node12row008
  | 9 => node12row009
  | 10 => node12row010
  | 11 => node12row011
  | 12 => node12row012
  | 13 => node12row013
  | 14 => node12row014
  | 15 => node12row015
  | 16 => node12row016
  | 17 => node12row017
  | 18 => node12row018
  | 19 => node12row019
  | 20 => node12row020
  | 21 => node12row021
  | 22 => node12row022
  | 23 => node12row023
  | 24 => node12row024
  | 25 => node12row025
  | 26 => node12row026
  | 27 => node12row027
  | 28 => node12row028
  | 29 => node12row029
  | 30 => node12row030
  | 31 => node12row031
  | 32 => node12row032
  | 33 => node12row033
  | 34 => node12row034
  | 35 => node12row035
  | 36 => node12row036
  | 37 => node12row037
  | 38 => node12row038
  | 39 => node12row039
  | 40 => node12row040
  | 41 => node12row041
  | 42 => node12row042
  | 43 => node12row043
  | 44 => node12row044
  | 45 => node12row045
  | 46 => node12row046
  | 47 => node12row047
  | 48 => node12row048
  | 49 => node12row049
  | 50 => node12row050
  | 51 => node12row051
  | 52 => node12row052
  | 53 => node12row053
  | 54 => node12row054
  | 55 => node12row055
  | 56 => node12row056
  | 57 => node12row057
  | 58 => node12row058
  | 59 => node12row059
  | 60 => node12row060
  | 61 => node12row061
  | 62 => node12row062
  | 63 => node12row063
  | 64 => node12row064
  | 65 => node12row065
  | 66 => node12row066
  | 67 => node12row067
  | 68 => node12row068
  | 69 => node12row069
  | 70 => node12row070
  | 71 => node12row071
  | 72 => node12row072
  | 73 => node12row073
  | 74 => node12row074
  | 75 => node12row075
  | 76 => node12row076
  | 77 => node12row077
  | 78 => node12row078
  | 79 => node12row079
  | 80 => node12row080
  | 81 => node12row081
  | 82 => node12row082
  | 83 => node12row083
  | 84 => node12row084
  | 85 => node12row085
  | 86 => node12row086
  | 87 => node12row087
  | 88 => node12row088
  | 89 => node12row089
  | 90 => node12row090
  | 91 => node12row091
  | 92 => node12row092
  | 93 => node12row093
  | 94 => node12row094
  | 95 => node12row095
  | 96 => node12row096
  | 97 => node12row097
  | 98 => node12row098
  | 99 => node12row099
  | 100 => node12row100
  | 101 => node12row101
  | 102 => node12row102
  | 103 => node12row103
  | 104 => node12row104
  | 105 => node12row105
  | 106 => node12row106
  | 107 => node12row107
  | 108 => node12row108
  | 109 => node12row109
  | 110 => node12row110
  | 111 => node12row111
  | 112 => node12row112
  | 113 => node12row113
  | 114 => node12row114
  | _ => []

def node12At (i j : ℕ) := (node12Row i).getD j (0,0)

theorem node12_rows (i : ℕ) (hi : i < 115) :
    node12Check (min 215 (238-i)) (node12Row i) (node12Row (i-1)) = true := by
  interval_cases i
  · exact node12_check_000
  · exact node12_check_001
  · exact node12_check_002
  · exact node12_check_003
  · exact node12_check_004
  · exact node12_check_005
  · exact node12_check_006
  · exact node12_check_007
  · exact node12_check_008
  · exact node12_check_009
  · exact node12_check_010
  · exact node12_check_011
  · exact node12_check_012
  · exact node12_check_013
  · exact node12_check_014
  · exact node12_check_015
  · exact node12_check_016
  · exact node12_check_017
  · exact node12_check_018
  · exact node12_check_019
  · exact node12_check_020
  · exact node12_check_021
  · exact node12_check_022
  · exact node12_check_023
  · exact node12_check_024
  · exact node12_check_025
  · exact node12_check_026
  · exact node12_check_027
  · exact node12_check_028
  · exact node12_check_029
  · exact node12_check_030
  · exact node12_check_031
  · exact node12_check_032
  · exact node12_check_033
  · exact node12_check_034
  · exact node12_check_035
  · exact node12_check_036
  · exact node12_check_037
  · exact node12_check_038
  · exact node12_check_039
  · exact node12_check_040
  · exact node12_check_041
  · exact node12_check_042
  · exact node12_check_043
  · exact node12_check_044
  · exact node12_check_045
  · exact node12_check_046
  · exact node12_check_047
  · exact node12_check_048
  · exact node12_check_049
  · exact node12_check_050
  · exact node12_check_051
  · exact node12_check_052
  · exact node12_check_053
  · exact node12_check_054
  · exact node12_check_055
  · exact node12_check_056
  · exact node12_check_057
  · exact node12_check_058
  · exact node12_check_059
  · exact node12_check_060
  · exact node12_check_061
  · exact node12_check_062
  · exact node12_check_063
  · exact node12_check_064
  · exact node12_check_065
  · exact node12_check_066
  · exact node12_check_067
  · exact node12_check_068
  · exact node12_check_069
  · exact node12_check_070
  · exact node12_check_071
  · exact node12_check_072
  · exact node12_check_073
  · exact node12_check_074
  · exact node12_check_075
  · exact node12_check_076
  · exact node12_check_077
  · exact node12_check_078
  · exact node12_check_079
  · exact node12_check_080
  · exact node12_check_081
  · exact node12_check_082
  · exact node12_check_083
  · exact node12_check_084
  · exact node12_check_085
  · exact node12_check_086
  · exact node12_check_087
  · exact node12_check_088
  · exact node12_check_089
  · exact node12_check_090
  · exact node12_check_091
  · exact node12_check_092
  · exact node12_check_093
  · exact node12_check_094
  · exact node12_check_095
  · exact node12_check_096
  · exact node12_check_097
  · exact node12_check_098
  · exact node12_check_099
  · exact node12_check_100
  · exact node12_check_101
  · exact node12_check_102
  · exact node12_check_103
  · exact node12_check_104
  · exact node12_check_105
  · exact node12_check_106
  · exact node12_check_107
  · exact node12_check_108
  · exact node12_check_109
  · exact node12_check_110
  · exact node12_check_111
  · exact node12_check_112
  · exact node12_check_113
  · exact node12_check_114

def Node12Site (i j : ℕ) : Prop := i < 115 ∧ j < 215 ∧ i+j ≤ 237

theorem node12_at {i j : ℕ} (h : Node12Site i j) :
    (((node12Within (node12At i j).1 = true ∧ node12Within (node12At i j).2 = true) ∧
    (if j = 0 then true else node12Near (node12At i j) (node12At i (j-1))) = true) ∧
    node12Near (node12At i j) (node12At (i-1) j) = true) := by
  have hh := node12_rows i h.1
  unfold node12Check at hh
  have hj : j ∈ List.range (min 215 (238-i)) := by
    rw [List.mem_range]
    unfold Node12Site at h
    omega
  simp only [Bool.and_eq_true] at hh
  have hb := List.all_eq_true.mp hh.2 j hj
  simpa only [node12At,Bool.and_eq_true] using hb

end Selection
