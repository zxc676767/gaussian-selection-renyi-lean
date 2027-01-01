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

theorem bind18_span_02 : ∀ i, 0 ≤ i → i < 119 → word17nzVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Pair i)) := by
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
  let P := fun i : ℕ => word17nzVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Pair i))
  exact
    (merge P 0 59 119
      (merge P 0 29 59
        (merge P 0 14 29
          (merge P 0 7 14
            (merge P 0 3 7
              (merge P 0 1 3
                (one P 0 (by exact (show word17nzVector 0 = word17nzData000 by decide +kernel).trans (by exact bind17_nz_000)))
                (merge P 1 2 3
                  (one P 1 (by exact (show word17nzVector 1 = word17nzData001 by decide +kernel).trans (by exact bind17_nz_001)))
                  (one P 2 (by exact (show word17nzVector 2 = word17nzData002 by decide +kernel).trans (by exact bind17_nz_002)))))
              (merge P 3 5 7
                (merge P 3 4 5
                  (one P 3 (by exact (show word17nzVector 3 = word17nzData003 by decide +kernel).trans (by exact bind17_nz_003)))
                  (one P 4 (by exact (show word17nzVector 4 = word17nzData004 by decide +kernel).trans (by exact bind17_nz_004))))
                (merge P 5 6 7
                  (one P 5 (by exact (show word17nzVector 5 = word17nzData005 by decide +kernel).trans (by exact bind17_nz_005)))
                  (one P 6 (by exact (show word17nzVector 6 = word17nzData006 by decide +kernel).trans (by exact bind17_nz_006))))))
            (merge P 7 10 14
              (merge P 7 8 10
                (one P 7 (by exact (show word17nzVector 7 = word17nzData007 by decide +kernel).trans (by exact bind17_nz_007)))
                (merge P 8 9 10
                  (one P 8 (by exact (show word17nzVector 8 = word17nzData008 by decide +kernel).trans (by exact bind17_nz_008)))
                  (one P 9 (by exact (show word17nzVector 9 = word17nzData009 by decide +kernel).trans (by exact bind17_nz_009)))))
              (merge P 10 12 14
                (merge P 10 11 12
                  (one P 10 (by exact (show word17nzVector 10 = word17nzData010 by decide +kernel).trans (by exact bind17_nz_010)))
                  (one P 11 (by exact (show word17nzVector 11 = word17nzData011 by decide +kernel).trans (by exact bind17_nz_011))))
                (merge P 12 13 14
                  (one P 12 (by exact (show word17nzVector 12 = word17nzData012 by decide +kernel).trans (by exact bind17_nz_012)))
                  (one P 13 (by exact (show word17nzVector 13 = word17nzData013 by decide +kernel).trans (by exact bind17_nz_013)))))))
          (merge P 14 21 29
            (merge P 14 17 21
              (merge P 14 15 17
                (one P 14 (by exact (show word17nzVector 14 = word17nzData014 by decide +kernel).trans (by exact bind17_nz_014)))
                (merge P 15 16 17
                  (one P 15 (by exact (show word17nzVector 15 = word17nzData015 by decide +kernel).trans (by exact bind17_nz_015)))
                  (one P 16 (by exact (show word17nzVector 16 = word17nzData016 by decide +kernel).trans (by exact bind17_nz_016)))))
              (merge P 17 19 21
                (merge P 17 18 19
                  (one P 17 (by exact (show word17nzVector 17 = word17nzData017 by decide +kernel).trans (by exact bind17_nz_017)))
                  (one P 18 (by exact (show word17nzVector 18 = word17nzData018 by decide +kernel).trans (by exact bind17_nz_018))))
                (merge P 19 20 21
                  (one P 19 (by exact (show word17nzVector 19 = word17nzData019 by decide +kernel).trans (by exact bind17_nz_019)))
                  (one P 20 (by exact (show word17nzVector 20 = word17nzData020 by decide +kernel).trans (by exact bind17_nz_020))))))
            (merge P 21 25 29
              (merge P 21 23 25
                (merge P 21 22 23
                  (one P 21 (by exact (show word17nzVector 21 = word17nzData021 by decide +kernel).trans (by exact bind17_nz_021)))
                  (one P 22 (by exact (show word17nzVector 22 = word17nzData022 by decide +kernel).trans (by exact bind17_nz_022))))
                (merge P 23 24 25
                  (one P 23 (by exact (show word17nzVector 23 = word17nzData023 by decide +kernel).trans (by exact bind17_nz_023)))
                  (one P 24 (by exact (show word17nzVector 24 = word17nzData024 by decide +kernel).trans (by exact bind17_nz_024)))))
              (merge P 25 27 29
                (merge P 25 26 27
                  (one P 25 (by exact (show word17nzVector 25 = word17nzData025 by decide +kernel).trans (by exact bind17_nz_025)))
                  (one P 26 (by exact (show word17nzVector 26 = word17nzData026 by decide +kernel).trans (by exact bind17_nz_026))))
                (merge P 27 28 29
                  (one P 27 (by exact (show word17nzVector 27 = word17nzData027 by decide +kernel).trans (by exact bind17_nz_027)))
                  (one P 28 (by exact (show word17nzVector 28 = word17nzData028 by decide +kernel).trans (by exact bind17_nz_028))))))))
        (merge P 29 44 59
          (merge P 29 36 44
            (merge P 29 32 36
              (merge P 29 30 32
                (one P 29 (by exact (show word17nzVector 29 = word17nzData029 by decide +kernel).trans (by exact bind17_nz_029)))
                (merge P 30 31 32
                  (one P 30 (by exact (show word17nzVector 30 = word17nzData030 by decide +kernel).trans (by exact bind17_nz_030)))
                  (one P 31 (by exact (show word17nzVector 31 = word17nzData031 by decide +kernel).trans (by exact bind17_nz_031)))))
              (merge P 32 34 36
                (merge P 32 33 34
                  (one P 32 (by exact (show word17nzVector 32 = word17nzData032 by decide +kernel).trans (by exact bind17_nz_032)))
                  (one P 33 (by exact (show word17nzVector 33 = word17nzData033 by decide +kernel).trans (by exact bind17_nz_033))))
                (merge P 34 35 36
                  (one P 34 (by exact (show word17nzVector 34 = word17nzData034 by decide +kernel).trans (by exact bind17_nz_034)))
                  (one P 35 (by exact (show word17nzVector 35 = word17nzData035 by decide +kernel).trans (by exact bind17_nz_035))))))
            (merge P 36 40 44
              (merge P 36 38 40
                (merge P 36 37 38
                  (one P 36 (by exact (show word17nzVector 36 = word17nzData036 by decide +kernel).trans (by exact bind17_nz_036)))
                  (one P 37 (by exact (show word17nzVector 37 = word17nzData037 by decide +kernel).trans (by exact bind17_nz_037))))
                (merge P 38 39 40
                  (one P 38 (by exact (show word17nzVector 38 = word17nzData038 by decide +kernel).trans (by exact bind17_nz_038)))
                  (one P 39 (by exact (show word17nzVector 39 = word17nzData039 by decide +kernel).trans (by exact bind17_nz_039)))))
              (merge P 40 42 44
                (merge P 40 41 42
                  (one P 40 (by exact (show word17nzVector 40 = word17nzData040 by decide +kernel).trans (by exact bind17_nz_040)))
                  (one P 41 (by exact (show word17nzVector 41 = word17nzData041 by decide +kernel).trans (by exact bind17_nz_041))))
                (merge P 42 43 44
                  (one P 42 (by exact (show word17nzVector 42 = word17nzData042 by decide +kernel).trans (by exact bind17_nz_042)))
                  (one P 43 (by exact (show word17nzVector 43 = word17nzData043 by decide +kernel).trans (by exact bind17_nz_043)))))))
          (merge P 44 51 59
            (merge P 44 47 51
              (merge P 44 45 47
                (one P 44 (by exact (show word17nzVector 44 = word17nzData044 by decide +kernel).trans (by exact bind17_nz_044)))
                (merge P 45 46 47
                  (one P 45 (by exact (show word17nzVector 45 = word17nzData045 by decide +kernel).trans (by exact bind17_nz_045)))
                  (one P 46 (by exact (show word17nzVector 46 = word17nzData046 by decide +kernel).trans (by exact bind17_nz_046)))))
              (merge P 47 49 51
                (merge P 47 48 49
                  (one P 47 (by exact (show word17nzVector 47 = word17nzData047 by decide +kernel).trans (by exact bind17_nz_047)))
                  (one P 48 (by exact (show word17nzVector 48 = word17nzData048 by decide +kernel).trans (by exact bind17_nz_048))))
                (merge P 49 50 51
                  (one P 49 (by exact (show word17nzVector 49 = word17nzData049 by decide +kernel).trans (by exact bind17_nz_049)))
                  (one P 50 (by exact (show word17nzVector 50 = word17nzData050 by decide +kernel).trans (by exact bind17_nz_050))))))
            (merge P 51 55 59
              (merge P 51 53 55
                (merge P 51 52 53
                  (one P 51 (by exact (show word17nzVector 51 = word17nzData051 by decide +kernel).trans (by exact bind17_nz_051)))
                  (one P 52 (by exact (show word17nzVector 52 = word17nzData052 by decide +kernel).trans (by exact bind17_nz_052))))
                (merge P 53 54 55
                  (one P 53 (by exact (show word17nzVector 53 = word17nzData053 by decide +kernel).trans (by exact bind17_nz_053)))
                  (one P 54 (by exact (show word17nzVector 54 = word17nzData054 by decide +kernel).trans (by exact bind17_nz_054)))))
              (merge P 55 57 59
                (merge P 55 56 57
                  (one P 55 (by exact (show word17nzVector 55 = word17nzData055 by decide +kernel).trans (by exact bind17_nz_055)))
                  (one P 56 (by exact (show word17nzVector 56 = word17nzData056 by decide +kernel).trans (by exact bind17_nz_056))))
                (merge P 57 58 59
                  (one P 57 (by exact (show word17nzVector 57 = word17nzData057 by decide +kernel).trans (by exact bind17_nz_057)))
                  (one P 58 (by exact (show word17nzVector 58 = word17nzData058 by decide +kernel).trans (by exact bind17_nz_058)))))))))
      (merge P 59 89 119
        (merge P 59 74 89
          (merge P 59 66 74
            (merge P 59 62 66
              (merge P 59 60 62
                (one P 59 (by exact (show word17nzVector 59 = word17nzData059 by decide +kernel).trans (by exact bind17_nz_059)))
                (merge P 60 61 62
                  (one P 60 (by exact (show word17nzVector 60 = word17nzData060 by decide +kernel).trans (by exact bind17_nz_060)))
                  (one P 61 (by exact (show word17nzVector 61 = word17nzData061 by decide +kernel).trans (by exact bind17_nz_061)))))
              (merge P 62 64 66
                (merge P 62 63 64
                  (one P 62 (by exact (show word17nzVector 62 = word17nzData062 by decide +kernel).trans (by exact bind17_nz_062)))
                  (one P 63 (by exact (show word17nzVector 63 = word17nzData063 by decide +kernel).trans (by exact bind17_nz_063))))
                (merge P 64 65 66
                  (one P 64 (by exact (show word17nzVector 64 = word17nzData064 by decide +kernel).trans (by exact bind17_nz_064)))
                  (one P 65 (by exact (show word17nzVector 65 = word17nzData065 by decide +kernel).trans (by exact bind17_nz_065))))))
            (merge P 66 70 74
              (merge P 66 68 70
                (merge P 66 67 68
                  (one P 66 (by exact (show word17nzVector 66 = word17nzData066 by decide +kernel).trans (by exact bind17_nz_066)))
                  (one P 67 (by exact (show word17nzVector 67 = word17nzData067 by decide +kernel).trans (by exact bind17_nz_067))))
                (merge P 68 69 70
                  (one P 68 (by exact (show word17nzVector 68 = word17nzData068 by decide +kernel).trans (by exact bind17_nz_068)))
                  (one P 69 (by exact (show word17nzVector 69 = word17nzData069 by decide +kernel).trans (by exact bind17_nz_069)))))
              (merge P 70 72 74
                (merge P 70 71 72
                  (one P 70 (by exact (show word17nzVector 70 = word17nzData070 by decide +kernel).trans (by exact bind17_nz_070)))
                  (one P 71 (by exact (show word17nzVector 71 = word17nzData071 by decide +kernel).trans (by exact bind17_nz_071))))
                (merge P 72 73 74
                  (one P 72 (by exact (show word17nzVector 72 = word17nzData072 by decide +kernel).trans (by exact bind17_nz_072)))
                  (one P 73 (by exact (show word17nzVector 73 = word17nzData073 by decide +kernel).trans (by exact bind17_nz_073)))))))
          (merge P 74 81 89
            (merge P 74 77 81
              (merge P 74 75 77
                (one P 74 (by exact (show word17nzVector 74 = word17nzData074 by decide +kernel).trans (by exact bind17_nz_074)))
                (merge P 75 76 77
                  (one P 75 (by exact (show word17nzVector 75 = word17nzData075 by decide +kernel).trans (by exact bind17_nz_075)))
                  (one P 76 (by exact (show word17nzVector 76 = word17nzData076 by decide +kernel).trans (by exact bind17_nz_076)))))
              (merge P 77 79 81
                (merge P 77 78 79
                  (one P 77 (by exact (show word17nzVector 77 = word17nzData077 by decide +kernel).trans (by exact bind17_nz_077)))
                  (one P 78 (by exact (show word17nzVector 78 = word17nzData078 by decide +kernel).trans (by exact bind17_nz_078))))
                (merge P 79 80 81
                  (one P 79 (by exact (show word17nzVector 79 = word17nzData079 by decide +kernel).trans (by exact bind17_nz_079)))
                  (one P 80 (by exact (show word17nzVector 80 = word17nzData080 by decide +kernel).trans (by exact bind17_nz_080))))))
            (merge P 81 85 89
              (merge P 81 83 85
                (merge P 81 82 83
                  (one P 81 (by exact (show word17nzVector 81 = word17nzData081 by decide +kernel).trans (by exact bind17_nz_081)))
                  (one P 82 (by exact (show word17nzVector 82 = word17nzData082 by decide +kernel).trans (by exact bind17_nz_082))))
                (merge P 83 84 85
                  (one P 83 (by exact (show word17nzVector 83 = word17nzData083 by decide +kernel).trans (by exact bind17_nz_083)))
                  (one P 84 (by exact (show word17nzVector 84 = word17nzData084 by decide +kernel).trans (by exact bind17_nz_084)))))
              (merge P 85 87 89
                (merge P 85 86 87
                  (one P 85 (by exact (show word17nzVector 85 = word17nzData085 by decide +kernel).trans (by exact bind17_nz_085)))
                  (one P 86 (by exact (show word17nzVector 86 = word17nzData086 by decide +kernel).trans (by exact bind17_nz_086))))
                (merge P 87 88 89
                  (one P 87 (by exact (show word17nzVector 87 = word17nzData087 by decide +kernel).trans (by exact bind17_nz_087)))
                  (one P 88 (by exact (show word17nzVector 88 = word17nzData088 by decide +kernel).trans (by exact bind17_nz_088))))))))
        (merge P 89 104 119
          (merge P 89 96 104
            (merge P 89 92 96
              (merge P 89 90 92
                (one P 89 (by exact (show word17nzVector 89 = word17nzData089 by decide +kernel).trans (by exact bind17_nz_089)))
                (merge P 90 91 92
                  (one P 90 (by exact (show word17nzVector 90 = word17nzData090 by decide +kernel).trans (by exact bind17_nz_090)))
                  (one P 91 (by exact (show word17nzVector 91 = word17nzData091 by decide +kernel).trans (by exact bind17_nz_091)))))
              (merge P 92 94 96
                (merge P 92 93 94
                  (one P 92 (by exact (show word17nzVector 92 = word17nzData092 by decide +kernel).trans (by exact bind17_nz_092)))
                  (one P 93 (by exact (show word17nzVector 93 = word17nzData093 by decide +kernel).trans (by exact bind17_nz_093))))
                (merge P 94 95 96
                  (one P 94 (by exact (show word17nzVector 94 = word17nzData094 by decide +kernel).trans (by exact bind17_nz_094)))
                  (one P 95 (by exact (show word17nzVector 95 = word17nzData095 by decide +kernel).trans (by exact bind17_nz_095))))))
            (merge P 96 100 104
              (merge P 96 98 100
                (merge P 96 97 98
                  (one P 96 (by exact (show word17nzVector 96 = word17nzData096 by decide +kernel).trans (by exact bind17_nz_096)))
                  (one P 97 (by exact (show word17nzVector 97 = word17nzData097 by decide +kernel).trans (by exact bind17_nz_097))))
                (merge P 98 99 100
                  (one P 98 (by exact (show word17nzVector 98 = word17nzData098 by decide +kernel).trans (by exact bind17_nz_098)))
                  (one P 99 (by exact (show word17nzVector 99 = word17nzData099 by decide +kernel).trans (by exact bind17_nz_099)))))
              (merge P 100 102 104
                (merge P 100 101 102
                  (one P 100 (by exact (show word17nzVector 100 = word17nzData100 by decide +kernel).trans (by exact bind17_nz_100)))
                  (one P 101 (by exact (show word17nzVector 101 = word17nzData101 by decide +kernel).trans (by exact bind17_nz_101))))
                (merge P 102 103 104
                  (one P 102 (by exact (show word17nzVector 102 = word17nzData102 by decide +kernel).trans (by exact bind17_nz_102)))
                  (one P 103 (by exact (show word17nzVector 103 = word17nzData103 by decide +kernel).trans (by exact bind17_nz_103)))))))
          (merge P 104 111 119
            (merge P 104 107 111
              (merge P 104 105 107
                (one P 104 (by exact (show word17nzVector 104 = word17nzData104 by decide +kernel).trans (by exact bind17_nz_104)))
                (merge P 105 106 107
                  (one P 105 (by exact (show word17nzVector 105 = word17nzData105 by decide +kernel).trans (by exact bind17_nz_105)))
                  (one P 106 (by exact (show word17nzVector 106 = word17nzData106 by decide +kernel).trans (by exact bind17_nz_106)))))
              (merge P 107 109 111
                (merge P 107 108 109
                  (one P 107 (by exact (show word17nzVector 107 = word17nzData107 by decide +kernel).trans (by exact bind17_nz_107)))
                  (one P 108 (by exact (show word17nzVector 108 = word17nzData108 by decide +kernel).trans (by exact bind17_nz_108))))
                (merge P 109 110 111
                  (one P 109 (by exact (show word17nzVector 109 = word17nzData109 by decide +kernel).trans (by exact bind17_nz_109)))
                  (one P 110 (by exact (show word17nzVector 110 = word17nzData110 by decide +kernel).trans (by exact bind17_nz_110))))))
            (merge P 111 115 119
              (merge P 111 113 115
                (merge P 111 112 113
                  (one P 111 (by exact (show word17nzVector 111 = word17nzData111 by decide +kernel).trans (by exact bind17_nz_111)))
                  (one P 112 (by exact (show word17nzVector 112 = word17nzData112 by decide +kernel).trans (by exact bind17_nz_112))))
                (merge P 113 114 115
                  (one P 113 (by exact (show word17nzVector 113 = word17nzData113 by decide +kernel).trans (by exact bind17_nz_113)))
                  (one P 114 (by exact (show word17nzVector 114 = word17nzData114 by decide +kernel).trans (by exact bind17_nz_114)))))
              (merge P 115 117 119
                (merge P 115 116 117
                  (one P 115 (by exact (show word17nzVector 115 = word17nzData115 by decide +kernel).trans (by exact bind17_nz_115)))
                  (one P 116 (by exact (show word17nzVector 116 = word17nzData116 by decide +kernel).trans (by exact bind17_nz_116))))
                (merge P 117 118 119
                  (one P 117 (by exact (show word17nzVector 117 = word17nzData117 by decide +kernel).trans (by exact bind17_nz_117)))
                  (one P 118 (by exact (show word17nzVector 118 = word17nzData118 by decide +kernel).trans (by exact bind17_nz_118))))))))))

end Selection
