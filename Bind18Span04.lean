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

theorem bind18_span_04 : ∀ i, 0 ≤ i → i < 119 → word17zVector i = pack17Right (fx17Filled bind17A (dot17Pair i)) := by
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
  let P := fun i : ℕ => word17zVector i = pack17Right (fx17Filled bind17A (dot17Pair i))
  exact
    (merge P 0 59 119
      (merge P 0 29 59
        (merge P 0 14 29
          (merge P 0 7 14
            (merge P 0 3 7
              (merge P 0 1 3
                (one P 0 (by exact (show word17zVector 0 = word17zData000 by decide +kernel).trans (by exact bind17_z_000)))
                (merge P 1 2 3
                  (one P 1 (by exact (show word17zVector 1 = word17zData001 by decide +kernel).trans (by exact bind17_z_001)))
                  (one P 2 (by exact (show word17zVector 2 = word17zData002 by decide +kernel).trans (by exact bind17_z_002)))))
              (merge P 3 5 7
                (merge P 3 4 5
                  (one P 3 (by exact (show word17zVector 3 = word17zData003 by decide +kernel).trans (by exact bind17_z_003)))
                  (one P 4 (by exact (show word17zVector 4 = word17zData004 by decide +kernel).trans (by exact bind17_z_004))))
                (merge P 5 6 7
                  (one P 5 (by exact (show word17zVector 5 = word17zData005 by decide +kernel).trans (by exact bind17_z_005)))
                  (one P 6 (by exact (show word17zVector 6 = word17zData006 by decide +kernel).trans (by exact bind17_z_006))))))
            (merge P 7 10 14
              (merge P 7 8 10
                (one P 7 (by exact (show word17zVector 7 = word17zData007 by decide +kernel).trans (by exact bind17_z_007)))
                (merge P 8 9 10
                  (one P 8 (by exact (show word17zVector 8 = word17zData008 by decide +kernel).trans (by exact bind17_z_008)))
                  (one P 9 (by exact (show word17zVector 9 = word17zData009 by decide +kernel).trans (by exact bind17_z_009)))))
              (merge P 10 12 14
                (merge P 10 11 12
                  (one P 10 (by exact (show word17zVector 10 = word17zData010 by decide +kernel).trans (by exact bind17_z_010)))
                  (one P 11 (by exact (show word17zVector 11 = word17zData011 by decide +kernel).trans (by exact bind17_z_011))))
                (merge P 12 13 14
                  (one P 12 (by exact (show word17zVector 12 = word17zData012 by decide +kernel).trans (by exact bind17_z_012)))
                  (one P 13 (by exact (show word17zVector 13 = word17zData013 by decide +kernel).trans (by exact bind17_z_013)))))))
          (merge P 14 21 29
            (merge P 14 17 21
              (merge P 14 15 17
                (one P 14 (by exact (show word17zVector 14 = word17zData014 by decide +kernel).trans (by exact bind17_z_014)))
                (merge P 15 16 17
                  (one P 15 (by exact (show word17zVector 15 = word17zData015 by decide +kernel).trans (by exact bind17_z_015)))
                  (one P 16 (by exact (show word17zVector 16 = word17zData016 by decide +kernel).trans (by exact bind17_z_016)))))
              (merge P 17 19 21
                (merge P 17 18 19
                  (one P 17 (by exact (show word17zVector 17 = word17zData017 by decide +kernel).trans (by exact bind17_z_017)))
                  (one P 18 (by exact (show word17zVector 18 = word17zData018 by decide +kernel).trans (by exact bind17_z_018))))
                (merge P 19 20 21
                  (one P 19 (by exact (show word17zVector 19 = word17zData019 by decide +kernel).trans (by exact bind17_z_019)))
                  (one P 20 (by exact (show word17zVector 20 = word17zData020 by decide +kernel).trans (by exact bind17_z_020))))))
            (merge P 21 25 29
              (merge P 21 23 25
                (merge P 21 22 23
                  (one P 21 (by exact (show word17zVector 21 = word17zData021 by decide +kernel).trans (by exact bind17_z_021)))
                  (one P 22 (by exact (show word17zVector 22 = word17zData022 by decide +kernel).trans (by exact bind17_z_022))))
                (merge P 23 24 25
                  (one P 23 (by exact (show word17zVector 23 = word17zData023 by decide +kernel).trans (by exact bind17_z_023)))
                  (one P 24 (by exact (show word17zVector 24 = word17zData024 by decide +kernel).trans (by exact bind17_z_024)))))
              (merge P 25 27 29
                (merge P 25 26 27
                  (one P 25 (by exact (show word17zVector 25 = word17zData025 by decide +kernel).trans (by exact bind17_z_025)))
                  (one P 26 (by exact (show word17zVector 26 = word17zData026 by decide +kernel).trans (by exact bind17_z_026))))
                (merge P 27 28 29
                  (one P 27 (by exact (show word17zVector 27 = word17zData027 by decide +kernel).trans (by exact bind17_z_027)))
                  (one P 28 (by exact (show word17zVector 28 = word17zData028 by decide +kernel).trans (by exact bind17_z_028))))))))
        (merge P 29 44 59
          (merge P 29 36 44
            (merge P 29 32 36
              (merge P 29 30 32
                (one P 29 (by exact (show word17zVector 29 = word17zData029 by decide +kernel).trans (by exact bind17_z_029)))
                (merge P 30 31 32
                  (one P 30 (by exact (show word17zVector 30 = word17zData030 by decide +kernel).trans (by exact bind17_z_030)))
                  (one P 31 (by exact (show word17zVector 31 = word17zData031 by decide +kernel).trans (by exact bind17_z_031)))))
              (merge P 32 34 36
                (merge P 32 33 34
                  (one P 32 (by exact (show word17zVector 32 = word17zData032 by decide +kernel).trans (by exact bind17_z_032)))
                  (one P 33 (by exact (show word17zVector 33 = word17zData033 by decide +kernel).trans (by exact bind17_z_033))))
                (merge P 34 35 36
                  (one P 34 (by exact (show word17zVector 34 = word17zData034 by decide +kernel).trans (by exact bind17_z_034)))
                  (one P 35 (by exact (show word17zVector 35 = word17zData035 by decide +kernel).trans (by exact bind17_z_035))))))
            (merge P 36 40 44
              (merge P 36 38 40
                (merge P 36 37 38
                  (one P 36 (by exact (show word17zVector 36 = word17zData036 by decide +kernel).trans (by exact bind17_z_036)))
                  (one P 37 (by exact (show word17zVector 37 = word17zData037 by decide +kernel).trans (by exact bind17_z_037))))
                (merge P 38 39 40
                  (one P 38 (by exact (show word17zVector 38 = word17zData038 by decide +kernel).trans (by exact bind17_z_038)))
                  (one P 39 (by exact (show word17zVector 39 = word17zData039 by decide +kernel).trans (by exact bind17_z_039)))))
              (merge P 40 42 44
                (merge P 40 41 42
                  (one P 40 (by exact (show word17zVector 40 = word17zData040 by decide +kernel).trans (by exact bind17_z_040)))
                  (one P 41 (by exact (show word17zVector 41 = word17zData041 by decide +kernel).trans (by exact bind17_z_041))))
                (merge P 42 43 44
                  (one P 42 (by exact (show word17zVector 42 = word17zData042 by decide +kernel).trans (by exact bind17_z_042)))
                  (one P 43 (by exact (show word17zVector 43 = word17zData043 by decide +kernel).trans (by exact bind17_z_043)))))))
          (merge P 44 51 59
            (merge P 44 47 51
              (merge P 44 45 47
                (one P 44 (by exact (show word17zVector 44 = word17zData044 by decide +kernel).trans (by exact bind17_z_044)))
                (merge P 45 46 47
                  (one P 45 (by exact (show word17zVector 45 = word17zData045 by decide +kernel).trans (by exact bind17_z_045)))
                  (one P 46 (by exact (show word17zVector 46 = word17zData046 by decide +kernel).trans (by exact bind17_z_046)))))
              (merge P 47 49 51
                (merge P 47 48 49
                  (one P 47 (by exact (show word17zVector 47 = word17zData047 by decide +kernel).trans (by exact bind17_z_047)))
                  (one P 48 (by exact (show word17zVector 48 = word17zData048 by decide +kernel).trans (by exact bind17_z_048))))
                (merge P 49 50 51
                  (one P 49 (by exact (show word17zVector 49 = word17zData049 by decide +kernel).trans (by exact bind17_z_049)))
                  (one P 50 (by exact (show word17zVector 50 = word17zData050 by decide +kernel).trans (by exact bind17_z_050))))))
            (merge P 51 55 59
              (merge P 51 53 55
                (merge P 51 52 53
                  (one P 51 (by exact (show word17zVector 51 = word17zData051 by decide +kernel).trans (by exact bind17_z_051)))
                  (one P 52 (by exact (show word17zVector 52 = word17zData052 by decide +kernel).trans (by exact bind17_z_052))))
                (merge P 53 54 55
                  (one P 53 (by exact (show word17zVector 53 = word17zData053 by decide +kernel).trans (by exact bind17_z_053)))
                  (one P 54 (by exact (show word17zVector 54 = word17zData054 by decide +kernel).trans (by exact bind17_z_054)))))
              (merge P 55 57 59
                (merge P 55 56 57
                  (one P 55 (by exact (show word17zVector 55 = word17zData055 by decide +kernel).trans (by exact bind17_z_055)))
                  (one P 56 (by exact (show word17zVector 56 = word17zData056 by decide +kernel).trans (by exact bind17_z_056))))
                (merge P 57 58 59
                  (one P 57 (by exact (show word17zVector 57 = word17zData057 by decide +kernel).trans (by exact bind17_z_057)))
                  (one P 58 (by exact (show word17zVector 58 = word17zData058 by decide +kernel).trans (by exact bind17_z_058)))))))))
      (merge P 59 89 119
        (merge P 59 74 89
          (merge P 59 66 74
            (merge P 59 62 66
              (merge P 59 60 62
                (one P 59 (by exact (show word17zVector 59 = word17zData059 by decide +kernel).trans (by exact bind17_z_059)))
                (merge P 60 61 62
                  (one P 60 (by exact (show word17zVector 60 = word17zData060 by decide +kernel).trans (by exact bind17_z_060)))
                  (one P 61 (by exact (show word17zVector 61 = word17zData061 by decide +kernel).trans (by exact bind17_z_061)))))
              (merge P 62 64 66
                (merge P 62 63 64
                  (one P 62 (by exact (show word17zVector 62 = word17zData062 by decide +kernel).trans (by exact bind17_z_062)))
                  (one P 63 (by exact (show word17zVector 63 = word17zData063 by decide +kernel).trans (by exact bind17_z_063))))
                (merge P 64 65 66
                  (one P 64 (by exact (show word17zVector 64 = word17zData064 by decide +kernel).trans (by exact bind17_z_064)))
                  (one P 65 (by exact (show word17zVector 65 = word17zData065 by decide +kernel).trans (by exact bind17_z_065))))))
            (merge P 66 70 74
              (merge P 66 68 70
                (merge P 66 67 68
                  (one P 66 (by exact (show word17zVector 66 = word17zData066 by decide +kernel).trans (by exact bind17_z_066)))
                  (one P 67 (by exact (show word17zVector 67 = word17zData067 by decide +kernel).trans (by exact bind17_z_067))))
                (merge P 68 69 70
                  (one P 68 (by exact (show word17zVector 68 = word17zData068 by decide +kernel).trans (by exact bind17_z_068)))
                  (one P 69 (by exact (show word17zVector 69 = word17zData069 by decide +kernel).trans (by exact bind17_z_069)))))
              (merge P 70 72 74
                (merge P 70 71 72
                  (one P 70 (by exact (show word17zVector 70 = word17zData070 by decide +kernel).trans (by exact bind17_z_070)))
                  (one P 71 (by exact (show word17zVector 71 = word17zData071 by decide +kernel).trans (by exact bind17_z_071))))
                (merge P 72 73 74
                  (one P 72 (by exact (show word17zVector 72 = word17zData072 by decide +kernel).trans (by exact bind17_z_072)))
                  (one P 73 (by exact (show word17zVector 73 = word17zData073 by decide +kernel).trans (by exact bind17_z_073)))))))
          (merge P 74 81 89
            (merge P 74 77 81
              (merge P 74 75 77
                (one P 74 (by exact (show word17zVector 74 = word17zData074 by decide +kernel).trans (by exact bind17_z_074)))
                (merge P 75 76 77
                  (one P 75 (by exact (show word17zVector 75 = word17zData075 by decide +kernel).trans (by exact bind17_z_075)))
                  (one P 76 (by exact (show word17zVector 76 = word17zData076 by decide +kernel).trans (by exact bind17_z_076)))))
              (merge P 77 79 81
                (merge P 77 78 79
                  (one P 77 (by exact (show word17zVector 77 = word17zData077 by decide +kernel).trans (by exact bind17_z_077)))
                  (one P 78 (by exact (show word17zVector 78 = word17zData078 by decide +kernel).trans (by exact bind17_z_078))))
                (merge P 79 80 81
                  (one P 79 (by exact (show word17zVector 79 = word17zData079 by decide +kernel).trans (by exact bind17_z_079)))
                  (one P 80 (by exact (show word17zVector 80 = word17zData080 by decide +kernel).trans (by exact bind17_z_080))))))
            (merge P 81 85 89
              (merge P 81 83 85
                (merge P 81 82 83
                  (one P 81 (by exact (show word17zVector 81 = word17zData081 by decide +kernel).trans (by exact bind17_z_081)))
                  (one P 82 (by exact (show word17zVector 82 = word17zData082 by decide +kernel).trans (by exact bind17_z_082))))
                (merge P 83 84 85
                  (one P 83 (by exact (show word17zVector 83 = word17zData083 by decide +kernel).trans (by exact bind17_z_083)))
                  (one P 84 (by exact (show word17zVector 84 = word17zData084 by decide +kernel).trans (by exact bind17_z_084)))))
              (merge P 85 87 89
                (merge P 85 86 87
                  (one P 85 (by exact (show word17zVector 85 = word17zData085 by decide +kernel).trans (by exact bind17_z_085)))
                  (one P 86 (by exact (show word17zVector 86 = word17zData086 by decide +kernel).trans (by exact bind17_z_086))))
                (merge P 87 88 89
                  (one P 87 (by exact (show word17zVector 87 = word17zData087 by decide +kernel).trans (by exact bind17_z_087)))
                  (one P 88 (by exact (show word17zVector 88 = word17zData088 by decide +kernel).trans (by exact bind17_z_088))))))))
        (merge P 89 104 119
          (merge P 89 96 104
            (merge P 89 92 96
              (merge P 89 90 92
                (one P 89 (by exact (show word17zVector 89 = word17zData089 by decide +kernel).trans (by exact bind17_z_089)))
                (merge P 90 91 92
                  (one P 90 (by exact (show word17zVector 90 = word17zData090 by decide +kernel).trans (by exact bind17_z_090)))
                  (one P 91 (by exact (show word17zVector 91 = word17zData091 by decide +kernel).trans (by exact bind17_z_091)))))
              (merge P 92 94 96
                (merge P 92 93 94
                  (one P 92 (by exact (show word17zVector 92 = word17zData092 by decide +kernel).trans (by exact bind17_z_092)))
                  (one P 93 (by exact (show word17zVector 93 = word17zData093 by decide +kernel).trans (by exact bind17_z_093))))
                (merge P 94 95 96
                  (one P 94 (by exact (show word17zVector 94 = word17zData094 by decide +kernel).trans (by exact bind17_z_094)))
                  (one P 95 (by exact (show word17zVector 95 = word17zData095 by decide +kernel).trans (by exact bind17_z_095))))))
            (merge P 96 100 104
              (merge P 96 98 100
                (merge P 96 97 98
                  (one P 96 (by exact (show word17zVector 96 = word17zData096 by decide +kernel).trans (by exact bind17_z_096)))
                  (one P 97 (by exact (show word17zVector 97 = word17zData097 by decide +kernel).trans (by exact bind17_z_097))))
                (merge P 98 99 100
                  (one P 98 (by exact (show word17zVector 98 = word17zData098 by decide +kernel).trans (by exact bind17_z_098)))
                  (one P 99 (by exact (show word17zVector 99 = word17zData099 by decide +kernel).trans (by exact bind17_z_099)))))
              (merge P 100 102 104
                (merge P 100 101 102
                  (one P 100 (by exact (show word17zVector 100 = word17zData100 by decide +kernel).trans (by exact bind17_z_100)))
                  (one P 101 (by exact (show word17zVector 101 = word17zData101 by decide +kernel).trans (by exact bind17_z_101))))
                (merge P 102 103 104
                  (one P 102 (by exact (show word17zVector 102 = word17zData102 by decide +kernel).trans (by exact bind17_z_102)))
                  (one P 103 (by exact (show word17zVector 103 = word17zData103 by decide +kernel).trans (by exact bind17_z_103)))))))
          (merge P 104 111 119
            (merge P 104 107 111
              (merge P 104 105 107
                (one P 104 (by exact (show word17zVector 104 = word17zData104 by decide +kernel).trans (by exact bind17_z_104)))
                (merge P 105 106 107
                  (one P 105 (by exact (show word17zVector 105 = word17zData105 by decide +kernel).trans (by exact bind17_z_105)))
                  (one P 106 (by exact (show word17zVector 106 = word17zData106 by decide +kernel).trans (by exact bind17_z_106)))))
              (merge P 107 109 111
                (merge P 107 108 109
                  (one P 107 (by exact (show word17zVector 107 = word17zData107 by decide +kernel).trans (by exact bind17_z_107)))
                  (one P 108 (by exact (show word17zVector 108 = word17zData108 by decide +kernel).trans (by exact bind17_z_108))))
                (merge P 109 110 111
                  (one P 109 (by exact (show word17zVector 109 = word17zData109 by decide +kernel).trans (by exact bind17_z_109)))
                  (one P 110 (by exact (show word17zVector 110 = word17zData110 by decide +kernel).trans (by exact bind17_z_110))))))
            (merge P 111 115 119
              (merge P 111 113 115
                (merge P 111 112 113
                  (one P 111 (by exact (show word17zVector 111 = word17zData111 by decide +kernel).trans (by exact bind17_z_111)))
                  (one P 112 (by exact (show word17zVector 112 = word17zData112 by decide +kernel).trans (by exact bind17_z_112))))
                (merge P 113 114 115
                  (one P 113 (by exact (show word17zVector 113 = word17zData113 by decide +kernel).trans (by exact bind17_z_113)))
                  (one P 114 (by exact (show word17zVector 114 = word17zData114 by decide +kernel).trans (by exact bind17_z_114)))))
              (merge P 115 117 119
                (merge P 115 116 117
                  (one P 115 (by exact (show word17zVector 115 = word17zData115 by decide +kernel).trans (by exact bind17_z_115)))
                  (one P 116 (by exact (show word17zVector 116 = word17zData116 by decide +kernel).trans (by exact bind17_z_116))))
                (merge P 117 118 119
                  (one P 117 (by exact (show word17zVector 117 = word17zData117 by decide +kernel).trans (by exact bind17_z_117)))
                  (one P 118 (by exact (show word17zVector 118 = word17zData118 by decide +kernel).trans (by exact bind17_z_118))))))))))

end Selection
