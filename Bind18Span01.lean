import Word17Vectors
import Bind17Check000
import Bind17Check001
import Bind17Check002
import Bind17Check003
import Bind17Check004
import Bind17Check005
import Bind17Check006
import Bind17Check007
import Bind17Check008
import Bind17Check009
import Bind17Check010
import Bind17Check011
import Bind17Check012
import Bind17Check013
import Bind17Check014
import Bind17Check015
import Bind17Check016
import Bind17Check017
import Bind17Check018
import Bind17Check019
import Bind17Check020
import Bind17Check021
import Bind17Check022
import Bind17Check023
import Bind17Check024
import Bind17Check025
import Bind17Check026
import Bind17Check027
import Bind17Check028
import Bind17Check029
import Bind17Check030
import Bind17Check031
import Bind17Check032
import Bind17Check033
import Bind17Check034
import Bind17Check035
import Bind17Check036
import Bind17Check037
import Bind17Check038
import Bind17Check039
import Bind17Check040
import Bind17Check041
import Bind17Check042
import Bind17Check043
import Bind17Check044
import Bind17Check045
import Bind17Check046
import Bind17Check047

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind18_span_01 : ∀ i, 0 ≤ i → i < 115 → word17nxVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Shift i)) := by
  have merge (P : ℕ → Prop) (a b c : ℕ)
      (h : ∀ i, a ≤ i → i < b → P i) (g : ∀ i, b ≤ i → i < c → P i) :
      ∀ i, a ≤ i → i < c → P i := by
    intro i hi hi'
    rcases lt_or_ge i b with e|e
    · exact h i hi e
    exact g i e hi'
  have one (P : ℕ → Prop) (a : ℕ) (h : P a) : ∀ i, a ≤ i → i < a+1 → P i := by
    intro i hi hi'
    have : i = a := by omega
    exact this.symm ▸ h
  let P := fun i : ℕ => word17nxVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Shift i))
  exact
    (merge P 0 57 115
      (merge P 0 28 57
        (merge P 0 14 28
          (merge P 0 7 14
            (merge P 0 3 7
              (merge P 0 1 3
                (one P 0 (by exact bind17_nx_000))
                (merge P 1 2 3
                  (one P 1 (by exact bind17_nx_001))
                  (one P 2 (by exact bind17_nx_002))))
              (merge P 3 5 7
                (merge P 3 4 5
                  (one P 3 (by exact bind17_nx_003))
                  (one P 4 (by exact bind17_nx_004)))
                (merge P 5 6 7
                  (one P 5 (by exact bind17_nx_005))
                  (one P 6 (by exact bind17_nx_006)))))
            (merge P 7 10 14
              (merge P 7 8 10
                (one P 7 (by exact bind17_nx_007))
                (merge P 8 9 10
                  (one P 8 (by exact bind17_nx_008))
                  (one P 9 (by exact bind17_nx_009))))
              (merge P 10 12 14
                (merge P 10 11 12
                  (one P 10 (by exact bind17_nx_010))
                  (one P 11 (by exact bind17_nx_011)))
                (merge P 12 13 14
                  (one P 12 (by exact bind17_nx_012))
                  (one P 13 (by exact bind17_nx_013))))))
          (merge P 14 21 28
            (merge P 14 17 21
              (merge P 14 15 17
                (one P 14 (by exact bind17_nx_014))
                (merge P 15 16 17
                  (one P 15 (by exact bind17_nx_015))
                  (one P 16 (by exact bind17_nx_016))))
              (merge P 17 19 21
                (merge P 17 18 19
                  (one P 17 (by exact bind17_nx_017))
                  (one P 18 (by exact bind17_nx_018)))
                (merge P 19 20 21
                  (one P 19 (by exact bind17_nx_019))
                  (one P 20 (by exact bind17_nx_020)))))
            (merge P 21 24 28
              (merge P 21 22 24
                (one P 21 (by exact bind17_nx_021))
                (merge P 22 23 24
                  (one P 22 (by exact bind17_nx_022))
                  (one P 23 (by exact bind17_nx_023))))
              (merge P 24 26 28
                (merge P 24 25 26
                  (one P 24 (by exact bind17_nx_024))
                  (one P 25 (by exact bind17_nx_025)))
                (merge P 26 27 28
                  (one P 26 (by exact bind17_nx_026))
                  (one P 27 (by exact bind17_nx_027)))))))
        (merge P 28 42 57
          (merge P 28 35 42
            (merge P 28 31 35
              (merge P 28 29 31
                (one P 28 (by exact bind17_nx_028))
                (merge P 29 30 31
                  (one P 29 (by exact bind17_nx_029))
                  (one P 30 (by exact bind17_nx_030))))
              (merge P 31 33 35
                (merge P 31 32 33
                  (one P 31 (by exact bind17_nx_031))
                  (one P 32 (by exact bind17_nx_032)))
                (merge P 33 34 35
                  (one P 33 (by exact bind17_nx_033))
                  (one P 34 (by exact bind17_nx_034)))))
            (merge P 35 38 42
              (merge P 35 36 38
                (one P 35 (by exact bind17_nx_035))
                (merge P 36 37 38
                  (one P 36 (by exact bind17_nx_036))
                  (one P 37 (by exact bind17_nx_037))))
              (merge P 38 40 42
                (merge P 38 39 40
                  (one P 38 (by exact bind17_nx_038))
                  (one P 39 (by exact bind17_nx_039)))
                (merge P 40 41 42
                  (one P 40 (by exact bind17_nx_040))
                  (one P 41 (by exact bind17_nx_041))))))
          (merge P 42 49 57
            (merge P 42 45 49
              (merge P 42 43 45
                (one P 42 (by exact bind17_nx_042))
                (merge P 43 44 45
                  (one P 43 (by exact bind17_nx_043))
                  (one P 44 (by exact bind17_nx_044))))
              (merge P 45 47 49
                (merge P 45 46 47
                  (one P 45 (by exact bind17_nx_045))
                  (one P 46 (by exact bind17_nx_046)))
                (merge P 47 48 49
                  (one P 47 (by exact bind17_nx_047))
                  (one P 48 (by exact bind17_nx_048)))))
            (merge P 49 53 57
              (merge P 49 51 53
                (merge P 49 50 51
                  (one P 49 (by exact bind17_nx_049))
                  (one P 50 (by exact bind17_nx_050)))
                (merge P 51 52 53
                  (one P 51 (by exact bind17_nx_051))
                  (one P 52 (by exact bind17_nx_052))))
              (merge P 53 55 57
                (merge P 53 54 55
                  (one P 53 (by exact bind17_nx_053))
                  (one P 54 (by exact bind17_nx_054)))
                (merge P 55 56 57
                  (one P 55 (by exact bind17_nx_055))
                  (one P 56 (by exact bind17_nx_056))))))))
      (merge P 57 86 115
        (merge P 57 71 86
          (merge P 57 64 71
            (merge P 57 60 64
              (merge P 57 58 60
                (one P 57 (by exact bind17_nx_057))
                (merge P 58 59 60
                  (one P 58 (by exact bind17_nx_058))
                  (one P 59 (by exact bind17_nx_059))))
              (merge P 60 62 64
                (merge P 60 61 62
                  (one P 60 (by exact bind17_nx_060))
                  (one P 61 (by exact bind17_nx_061)))
                (merge P 62 63 64
                  (one P 62 (by exact bind17_nx_062))
                  (one P 63 (by exact bind17_nx_063)))))
            (merge P 64 67 71
              (merge P 64 65 67
                (one P 64 (by exact bind17_nx_064))
                (merge P 65 66 67
                  (one P 65 (by exact bind17_nx_065))
                  (one P 66 (by exact bind17_nx_066))))
              (merge P 67 69 71
                (merge P 67 68 69
                  (one P 67 (by exact bind17_nx_067))
                  (one P 68 (by exact bind17_nx_068)))
                (merge P 69 70 71
                  (one P 69 (by exact bind17_nx_069))
                  (one P 70 (by exact bind17_nx_070))))))
          (merge P 71 78 86
            (merge P 71 74 78
              (merge P 71 72 74
                (one P 71 (by exact bind17_nx_071))
                (merge P 72 73 74
                  (one P 72 (by exact bind17_nx_072))
                  (one P 73 (by exact bind17_nx_073))))
              (merge P 74 76 78
                (merge P 74 75 76
                  (one P 74 (by exact bind17_nx_074))
                  (one P 75 (by exact bind17_nx_075)))
                (merge P 76 77 78
                  (one P 76 (by exact bind17_nx_076))
                  (one P 77 (by exact bind17_nx_077)))))
            (merge P 78 82 86
              (merge P 78 80 82
                (merge P 78 79 80
                  (one P 78 (by exact bind17_nx_078))
                  (one P 79 (by exact bind17_nx_079)))
                (merge P 80 81 82
                  (one P 80 (by exact bind17_nx_080))
                  (one P 81 (by exact bind17_nx_081))))
              (merge P 82 84 86
                (merge P 82 83 84
                  (one P 82 (by exact bind17_nx_082))
                  (one P 83 (by exact bind17_nx_083)))
                (merge P 84 85 86
                  (one P 84 (by exact bind17_nx_084))
                  (one P 85 (by exact bind17_nx_085)))))))
        (merge P 86 100 115
          (merge P 86 93 100
            (merge P 86 89 93
              (merge P 86 87 89
                (one P 86 (by exact bind17_nx_086))
                (merge P 87 88 89
                  (one P 87 (by exact bind17_nx_087))
                  (one P 88 (by exact bind17_nx_088))))
              (merge P 89 91 93
                (merge P 89 90 91
                  (one P 89 (by exact bind17_nx_089))
                  (one P 90 (by exact bind17_nx_090)))
                (merge P 91 92 93
                  (one P 91 (by exact bind17_nx_091))
                  (one P 92 (by exact bind17_nx_092)))))
            (merge P 93 96 100
              (merge P 93 94 96
                (one P 93 (by exact bind17_nx_093))
                (merge P 94 95 96
                  (one P 94 (by exact bind17_nx_094))
                  (one P 95 (by exact bind17_nx_095))))
              (merge P 96 98 100
                (merge P 96 97 98
                  (one P 96 (by exact bind17_nx_096))
                  (one P 97 (by exact bind17_nx_097)))
                (merge P 98 99 100
                  (one P 98 (by exact bind17_nx_098))
                  (one P 99 (by exact bind17_nx_099))))))
          (merge P 100 107 115
            (merge P 100 103 107
              (merge P 100 101 103
                (one P 100 (by exact bind17_nx_100))
                (merge P 101 102 103
                  (one P 101 (by exact bind17_nx_101))
                  (one P 102 (by exact bind17_nx_102))))
              (merge P 103 105 107
                (merge P 103 104 105
                  (one P 103 (by exact bind17_nx_103))
                  (one P 104 (by exact bind17_nx_104)))
                (merge P 105 106 107
                  (one P 105 (by exact bind17_nx_105))
                  (one P 106 (by exact bind17_nx_106)))))
            (merge P 107 111 115
              (merge P 107 109 111
                (merge P 107 108 109
                  (one P 107 (by exact bind17_nx_107))
                  (one P 108 (by exact bind17_nx_108)))
                (merge P 109 110 111
                  (one P 109 (by exact bind17_nx_109))
                  (one P 110 (by exact bind17_nx_110))))
              (merge P 111 113 115
                (merge P 111 112 113
                  (one P 111 (by exact bind17_nx_111))
                  (one P 112 (by exact bind17_nx_112)))
                (merge P 113 114 115
                  (one P 113 (by exact bind17_nx_113))
                  (one P 114 (by exact bind17_nx_114)))))))))

end Selection
