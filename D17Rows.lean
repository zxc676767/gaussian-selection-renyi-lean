import D17Table5
import Node12Join
import Mathlib.Tactic.IntervalCases

namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 12000

def diag17Row : ℕ → List Diag17Pair
  | 0 => diag17row000
  | 1 => diag17row001
  | 2 => diag17row002
  | 3 => diag17row003
  | 4 => diag17row004
  | 5 => diag17row005
  | 6 => diag17row006
  | 7 => diag17row007
  | 8 => diag17row008
  | 9 => diag17row009
  | 10 => diag17row010
  | 11 => diag17row011
  | 12 => diag17row012
  | 13 => diag17row013
  | 14 => diag17row014
  | 15 => diag17row015
  | 16 => diag17row016
  | 17 => diag17row017
  | 18 => diag17row018
  | 19 => diag17row019
  | 20 => diag17row020
  | 21 => diag17row021
  | 22 => diag17row022
  | 23 => diag17row023
  | 24 => diag17row024
  | 25 => diag17row025
  | 26 => diag17row026
  | 27 => diag17row027
  | 28 => diag17row028
  | 29 => diag17row029
  | 30 => diag17row030
  | 31 => diag17row031
  | 32 => diag17row032
  | 33 => diag17row033
  | 34 => diag17row034
  | 35 => diag17row035
  | 36 => diag17row036
  | 37 => diag17row037
  | 38 => diag17row038
  | 39 => diag17row039
  | 40 => diag17row040
  | 41 => diag17row041
  | 42 => diag17row042
  | 43 => diag17row043
  | 44 => diag17row044
  | 45 => diag17row045
  | 46 => diag17row046
  | 47 => diag17row047
  | 48 => diag17row048
  | 49 => diag17row049
  | 50 => diag17row050
  | 51 => diag17row051
  | 52 => diag17row052
  | 53 => diag17row053
  | 54 => diag17row054
  | 55 => diag17row055
  | 56 => diag17row056
  | 57 => diag17row057
  | 58 => diag17row058
  | 59 => diag17row059
  | 60 => diag17row060
  | 61 => diag17row061
  | 62 => diag17row062
  | 63 => diag17row063
  | 64 => diag17row064
  | 65 => diag17row065
  | 66 => diag17row066
  | 67 => diag17row067
  | 68 => diag17row068
  | 69 => diag17row069
  | 70 => diag17row070
  | 71 => diag17row071
  | 72 => diag17row072
  | 73 => diag17row073
  | 74 => diag17row074
  | 75 => diag17row075
  | 76 => diag17row076
  | 77 => diag17row077
  | 78 => diag17row078
  | 79 => diag17row079
  | 80 => diag17row080
  | 81 => diag17row081
  | 82 => diag17row082
  | 83 => diag17row083
  | 84 => diag17row084
  | 85 => diag17row085
  | 86 => diag17row086
  | 87 => diag17row087
  | 88 => diag17row088
  | 89 => diag17row089
  | 90 => diag17row090
  | 91 => diag17row091
  | 92 => diag17row092
  | 93 => diag17row093
  | 94 => diag17row094
  | 95 => diag17row095
  | 96 => diag17row096
  | 97 => diag17row097
  | 98 => diag17row098
  | 99 => diag17row099
  | 100 => diag17row100
  | 101 => diag17row101
  | 102 => diag17row102
  | 103 => diag17row103
  | 104 => diag17row104
  | 105 => diag17row105
  | 106 => diag17row106
  | 107 => diag17row107
  | 108 => diag17row108
  | 109 => diag17row109
  | 110 => diag17row110
  | 111 => diag17row111
  | 112 => diag17row112
  | 113 => diag17row113
  | 114 => diag17row114
  | _ => []

def diag17At (i j : ℕ) := (diag17Row i).getD j (0,0)

theorem diag17_rows (i : ℕ) (hi : i < 115) :
    diag17Check (min 215 (238-i)) (diag17Row i) (diag17Row (i-1)) = true := by
  interval_cases i
  · exact diag17_check_000
  · exact diag17_check_001
  · exact diag17_check_002
  · exact diag17_check_003
  · exact diag17_check_004
  · exact diag17_check_005
  · exact diag17_check_006
  · exact diag17_check_007
  · exact diag17_check_008
  · exact diag17_check_009
  · exact diag17_check_010
  · exact diag17_check_011
  · exact diag17_check_012
  · exact diag17_check_013
  · exact diag17_check_014
  · exact diag17_check_015
  · exact diag17_check_016
  · exact diag17_check_017
  · exact diag17_check_018
  · exact diag17_check_019
  · exact diag17_check_020
  · exact diag17_check_021
  · exact diag17_check_022
  · exact diag17_check_023
  · exact diag17_check_024
  · exact diag17_check_025
  · exact diag17_check_026
  · exact diag17_check_027
  · exact diag17_check_028
  · exact diag17_check_029
  · exact diag17_check_030
  · exact diag17_check_031
  · exact diag17_check_032
  · exact diag17_check_033
  · exact diag17_check_034
  · exact diag17_check_035
  · exact diag17_check_036
  · exact diag17_check_037
  · exact diag17_check_038
  · exact diag17_check_039
  · exact diag17_check_040
  · exact diag17_check_041
  · exact diag17_check_042
  · exact diag17_check_043
  · exact diag17_check_044
  · exact diag17_check_045
  · exact diag17_check_046
  · exact diag17_check_047
  · exact diag17_check_048
  · exact diag17_check_049
  · exact diag17_check_050
  · exact diag17_check_051
  · exact diag17_check_052
  · exact diag17_check_053
  · exact diag17_check_054
  · exact diag17_check_055
  · exact diag17_check_056
  · exact diag17_check_057
  · exact diag17_check_058
  · exact diag17_check_059
  · exact diag17_check_060
  · exact diag17_check_061
  · exact diag17_check_062
  · exact diag17_check_063
  · exact diag17_check_064
  · exact diag17_check_065
  · exact diag17_check_066
  · exact diag17_check_067
  · exact diag17_check_068
  · exact diag17_check_069
  · exact diag17_check_070
  · exact diag17_check_071
  · exact diag17_check_072
  · exact diag17_check_073
  · exact diag17_check_074
  · exact diag17_check_075
  · exact diag17_check_076
  · exact diag17_check_077
  · exact diag17_check_078
  · exact diag17_check_079
  · exact diag17_check_080
  · exact diag17_check_081
  · exact diag17_check_082
  · exact diag17_check_083
  · exact diag17_check_084
  · exact diag17_check_085
  · exact diag17_check_086
  · exact diag17_check_087
  · exact diag17_check_088
  · exact diag17_check_089
  · exact diag17_check_090
  · exact diag17_check_091
  · exact diag17_check_092
  · exact diag17_check_093
  · exact diag17_check_094
  · exact diag17_check_095
  · exact diag17_check_096
  · exact diag17_check_097
  · exact diag17_check_098
  · exact diag17_check_099
  · exact diag17_check_100
  · exact diag17_check_101
  · exact diag17_check_102
  · exact diag17_check_103
  · exact diag17_check_104
  · exact diag17_check_105
  · exact diag17_check_106
  · exact diag17_check_107
  · exact diag17_check_108
  · exact diag17_check_109
  · exact diag17_check_110
  · exact diag17_check_111
  · exact diag17_check_112
  · exact diag17_check_113
  · exact diag17_check_114

theorem diag17_at {i j : ℕ} (h : Node12Site i j) :
    (((diag17Within (diag17At i j).1 = true ∧ diag17Within (diag17At i j).2 = true) ∧
    (if j = 0 then true else diag17Near (diag17At i j) (diag17At i (j-1))) = true) ∧
    diag17Near (diag17At i j) (diag17At (i-1) j) = true) := by
  have hh := diag17_rows i h.1
  unfold diag17Check at hh
  have hj : j ∈ List.range (min 215 (238-i)) := by
    rw [List.mem_range]
    unfold Node12Site at h
    omega
  simp only [Bool.and_eq_true] at hh
  have hb := List.all_eq_true.mp hh.2 j hj
  simpa only [diag17At,Bool.and_eq_true] using hb

end Selection
