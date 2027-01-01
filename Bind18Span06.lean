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

theorem bind18_span_06 : ∀ i, 0 ≤ i → i < 107 → word17yVector i = pack17Right (fx17Filled bind17A (dot17Shift i)) := by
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
  let P := fun i : ℕ => word17yVector i = pack17Right (fx17Filled bind17A (dot17Shift i))
  exact
    (merge P 0 53 107
      (merge P 0 26 53
        (merge P 0 13 26
          (merge P 0 6 13
            (merge P 0 3 6
              (merge P 0 1 3
                (one P 0 (by exact (show word17yVector 0 = word17yData000 by decide +kernel).trans (by exact bind17_y_000)))
                (merge P 1 2 3
                  (one P 1 (by exact (show word17yVector 1 = word17yData001 by decide +kernel).trans (by exact bind17_y_001)))
                  (one P 2 (by exact (show word17yVector 2 = word17yData002 by decide +kernel).trans (by exact bind17_y_002)))))
              (merge P 3 4 6
                (one P 3 (by exact (show word17yVector 3 = word17yData003 by decide +kernel).trans (by exact bind17_y_003)))
                (merge P 4 5 6
                  (one P 4 (by exact (show word17yVector 4 = word17yData004 by decide +kernel).trans (by exact bind17_y_004)))
                  (one P 5 (by exact (show word17yVector 5 = word17yData005 by decide +kernel).trans (by exact bind17_y_005))))))
            (merge P 6 9 13
              (merge P 6 7 9
                (one P 6 (by exact (show word17yVector 6 = word17yData006 by decide +kernel).trans (by exact bind17_y_006)))
                (merge P 7 8 9
                  (one P 7 (by exact (show word17yVector 7 = word17yData007 by decide +kernel).trans (by exact bind17_y_007)))
                  (one P 8 (by exact (show word17yVector 8 = word17yData008 by decide +kernel).trans (by exact bind17_y_008)))))
              (merge P 9 11 13
                (merge P 9 10 11
                  (one P 9 (by exact (show word17yVector 9 = word17yData009 by decide +kernel).trans (by exact bind17_y_009)))
                  (one P 10 (by exact (show word17yVector 10 = word17yData010 by decide +kernel).trans (by exact bind17_y_010))))
                (merge P 11 12 13
                  (one P 11 (by exact (show word17yVector 11 = word17yData011 by decide +kernel).trans (by exact bind17_y_011)))
                  (one P 12 (by exact (show word17yVector 12 = word17yData012 by decide +kernel).trans (by exact bind17_y_012)))))))
          (merge P 13 19 26
            (merge P 13 16 19
              (merge P 13 14 16
                (one P 13 (by exact (show word17yVector 13 = word17yData013 by decide +kernel).trans (by exact bind17_y_013)))
                (merge P 14 15 16
                  (one P 14 (by exact (show word17yVector 14 = word17yData014 by decide +kernel).trans (by exact bind17_y_014)))
                  (one P 15 (by exact (show word17yVector 15 = word17yData015 by decide +kernel).trans (by exact bind17_y_015)))))
              (merge P 16 17 19
                (one P 16 (by exact (show word17yVector 16 = word17yData016 by decide +kernel).trans (by exact bind17_y_016)))
                (merge P 17 18 19
                  (one P 17 (by exact (show word17yVector 17 = word17yData017 by decide +kernel).trans (by exact bind17_y_017)))
                  (one P 18 (by exact (show word17yVector 18 = word17yData018 by decide +kernel).trans (by exact bind17_y_018))))))
            (merge P 19 22 26
              (merge P 19 20 22
                (one P 19 (by exact (show word17yVector 19 = word17yData019 by decide +kernel).trans (by exact bind17_y_019)))
                (merge P 20 21 22
                  (one P 20 (by exact (show word17yVector 20 = word17yData020 by decide +kernel).trans (by exact bind17_y_020)))
                  (one P 21 (by exact (show word17yVector 21 = word17yData021 by decide +kernel).trans (by exact bind17_y_021)))))
              (merge P 22 24 26
                (merge P 22 23 24
                  (one P 22 (by exact (show word17yVector 22 = word17yData022 by decide +kernel).trans (by exact bind17_y_022)))
                  (one P 23 (by exact (show word17yVector 23 = word17yData023 by decide +kernel).trans (by exact bind17_y_023))))
                (merge P 24 25 26
                  (one P 24 (by exact (show word17yVector 24 = word17yData024 by decide +kernel).trans (by exact bind17_y_024)))
                  (one P 25 (by exact (show word17yVector 25 = word17yData025 by decide +kernel).trans (by exact bind17_y_025))))))))
        (merge P 26 39 53
          (merge P 26 32 39
            (merge P 26 29 32
              (merge P 26 27 29
                (one P 26 (by exact (show word17yVector 26 = word17yData026 by decide +kernel).trans (by exact bind17_y_026)))
                (merge P 27 28 29
                  (one P 27 (by exact (show word17yVector 27 = word17yData027 by decide +kernel).trans (by exact bind17_y_027)))
                  (one P 28 (by exact (show word17yVector 28 = word17yData028 by decide +kernel).trans (by exact bind17_y_028)))))
              (merge P 29 30 32
                (one P 29 (by exact (show word17yVector 29 = word17yData029 by decide +kernel).trans (by exact bind17_y_029)))
                (merge P 30 31 32
                  (one P 30 (by exact (show word17yVector 30 = word17yData030 by decide +kernel).trans (by exact bind17_y_030)))
                  (one P 31 (by exact (show word17yVector 31 = word17yData031 by decide +kernel).trans (by exact bind17_y_031))))))
            (merge P 32 35 39
              (merge P 32 33 35
                (one P 32 (by exact (show word17yVector 32 = word17yData032 by decide +kernel).trans (by exact bind17_y_032)))
                (merge P 33 34 35
                  (one P 33 (by exact (show word17yVector 33 = word17yData033 by decide +kernel).trans (by exact bind17_y_033)))
                  (one P 34 (by exact (show word17yVector 34 = word17yData034 by decide +kernel).trans (by exact bind17_y_034)))))
              (merge P 35 37 39
                (merge P 35 36 37
                  (one P 35 (by exact (show word17yVector 35 = word17yData035 by decide +kernel).trans (by exact bind17_y_035)))
                  (one P 36 (by exact (show word17yVector 36 = word17yData036 by decide +kernel).trans (by exact bind17_y_036))))
                (merge P 37 38 39
                  (one P 37 (by exact (show word17yVector 37 = word17yData037 by decide +kernel).trans (by exact bind17_y_037)))
                  (one P 38 (by exact (show word17yVector 38 = word17yData038 by decide +kernel).trans (by exact bind17_y_038)))))))
          (merge P 39 46 53
            (merge P 39 42 46
              (merge P 39 40 42
                (one P 39 (by exact (show word17yVector 39 = word17yData039 by decide +kernel).trans (by exact bind17_y_039)))
                (merge P 40 41 42
                  (one P 40 (by exact (show word17yVector 40 = word17yData040 by decide +kernel).trans (by exact bind17_y_040)))
                  (one P 41 (by exact (show word17yVector 41 = word17yData041 by decide +kernel).trans (by exact bind17_y_041)))))
              (merge P 42 44 46
                (merge P 42 43 44
                  (one P 42 (by exact (show word17yVector 42 = word17yData042 by decide +kernel).trans (by exact bind17_y_042)))
                  (one P 43 (by exact (show word17yVector 43 = word17yData043 by decide +kernel).trans (by exact bind17_y_043))))
                (merge P 44 45 46
                  (one P 44 (by exact (show word17yVector 44 = word17yData044 by decide +kernel).trans (by exact bind17_y_044)))
                  (one P 45 (by exact (show word17yVector 45 = word17yData045 by decide +kernel).trans (by exact bind17_y_045))))))
            (merge P 46 49 53
              (merge P 46 47 49
                (one P 46 (by exact (show word17yVector 46 = word17yData046 by decide +kernel).trans (by exact bind17_y_046)))
                (merge P 47 48 49
                  (one P 47 (by exact (show word17yVector 47 = word17yData047 by decide +kernel).trans (by exact bind17_y_047)))
                  (one P 48 (by exact (show word17yVector 48 = word17yData048 by decide +kernel).trans (by exact bind17_y_048)))))
              (merge P 49 51 53
                (merge P 49 50 51
                  (one P 49 (by exact (show word17yVector 49 = word17yData049 by decide +kernel).trans (by exact bind17_y_049)))
                  (one P 50 (by exact (show word17yVector 50 = word17yData050 by decide +kernel).trans (by exact bind17_y_050))))
                (merge P 51 52 53
                  (one P 51 (by exact (show word17yVector 51 = word17yData051 by decide +kernel).trans (by exact bind17_y_051)))
                  (one P 52 (by exact (show word17yVector 52 = word17yData052 by decide +kernel).trans (by exact bind17_y_052)))))))))
      (merge P 53 80 107
        (merge P 53 66 80
          (merge P 53 59 66
            (merge P 53 56 59
              (merge P 53 54 56
                (one P 53 (by exact (show word17yVector 53 = word17yData053 by decide +kernel).trans (by exact bind17_y_053)))
                (merge P 54 55 56
                  (one P 54 (by exact (show word17yVector 54 = word17yData054 by decide +kernel).trans (by exact bind17_y_054)))
                  (one P 55 (by exact (show word17yVector 55 = word17yData055 by decide +kernel).trans (by exact bind17_y_055)))))
              (merge P 56 57 59
                (one P 56 (by exact (show word17yVector 56 = word17yData056 by decide +kernel).trans (by exact bind17_y_056)))
                (merge P 57 58 59
                  (one P 57 (by exact (show word17yVector 57 = word17yData057 by decide +kernel).trans (by exact bind17_y_057)))
                  (one P 58 (by exact (show word17yVector 58 = word17yData058 by decide +kernel).trans (by exact bind17_y_058))))))
            (merge P 59 62 66
              (merge P 59 60 62
                (one P 59 (by exact (show word17yVector 59 = word17yData059 by decide +kernel).trans (by exact bind17_y_059)))
                (merge P 60 61 62
                  (one P 60 (by exact (show word17yVector 60 = word17yData060 by decide +kernel).trans (by exact bind17_y_060)))
                  (one P 61 (by exact (show word17yVector 61 = word17yData061 by decide +kernel).trans (by exact bind17_y_061)))))
              (merge P 62 64 66
                (merge P 62 63 64
                  (one P 62 (by exact (show word17yVector 62 = word17yData062 by decide +kernel).trans (by exact bind17_y_062)))
                  (one P 63 (by exact (show word17yVector 63 = word17yData063 by decide +kernel).trans (by exact bind17_y_063))))
                (merge P 64 65 66
                  (one P 64 (by exact (show word17yVector 64 = word17yData064 by decide +kernel).trans (by exact bind17_y_064)))
                  (one P 65 (by exact (show word17yVector 65 = word17yData065 by decide +kernel).trans (by exact bind17_y_065)))))))
          (merge P 66 73 80
            (merge P 66 69 73
              (merge P 66 67 69
                (one P 66 (by exact (show word17yVector 66 = word17yData066 by decide +kernel).trans (by exact bind17_y_066)))
                (merge P 67 68 69
                  (one P 67 (by exact (show word17yVector 67 = word17yData067 by decide +kernel).trans (by exact bind17_y_067)))
                  (one P 68 (by exact (show word17yVector 68 = word17yData068 by decide +kernel).trans (by exact bind17_y_068)))))
              (merge P 69 71 73
                (merge P 69 70 71
                  (one P 69 (by exact (show word17yVector 69 = word17yData069 by decide +kernel).trans (by exact bind17_y_069)))
                  (one P 70 (by exact (show word17yVector 70 = word17yData070 by decide +kernel).trans (by exact bind17_y_070))))
                (merge P 71 72 73
                  (one P 71 (by exact (show word17yVector 71 = word17yData071 by decide +kernel).trans (by exact bind17_y_071)))
                  (one P 72 (by exact (show word17yVector 72 = word17yData072 by decide +kernel).trans (by exact bind17_y_072))))))
            (merge P 73 76 80
              (merge P 73 74 76
                (one P 73 (by exact (show word17yVector 73 = word17yData073 by decide +kernel).trans (by exact bind17_y_073)))
                (merge P 74 75 76
                  (one P 74 (by exact (show word17yVector 74 = word17yData074 by decide +kernel).trans (by exact bind17_y_074)))
                  (one P 75 (by exact (show word17yVector 75 = word17yData075 by decide +kernel).trans (by exact bind17_y_075)))))
              (merge P 76 78 80
                (merge P 76 77 78
                  (one P 76 (by exact (show word17yVector 76 = word17yData076 by decide +kernel).trans (by exact bind17_y_076)))
                  (one P 77 (by exact (show word17yVector 77 = word17yData077 by decide +kernel).trans (by exact bind17_y_077))))
                (merge P 78 79 80
                  (one P 78 (by exact (show word17yVector 78 = word17yData078 by decide +kernel).trans (by exact bind17_y_078)))
                  (one P 79 (by exact (show word17yVector 79 = word17yData079 by decide +kernel).trans (by exact bind17_y_079))))))))
        (merge P 80 93 107
          (merge P 80 86 93
            (merge P 80 83 86
              (merge P 80 81 83
                (one P 80 (by exact (show word17yVector 80 = word17yData080 by decide +kernel).trans (by exact bind17_y_080)))
                (merge P 81 82 83
                  (one P 81 (by exact (show word17yVector 81 = word17yData081 by decide +kernel).trans (by exact bind17_y_081)))
                  (one P 82 (by exact (show word17yVector 82 = word17yData082 by decide +kernel).trans (by exact bind17_y_082)))))
              (merge P 83 84 86
                (one P 83 (by exact (show word17yVector 83 = word17yData083 by decide +kernel).trans (by exact bind17_y_083)))
                (merge P 84 85 86
                  (one P 84 (by exact (show word17yVector 84 = word17yData084 by decide +kernel).trans (by exact bind17_y_084)))
                  (one P 85 (by exact (show word17yVector 85 = word17yData085 by decide +kernel).trans (by exact bind17_y_085))))))
            (merge P 86 89 93
              (merge P 86 87 89
                (one P 86 (by exact (show word17yVector 86 = word17yData086 by decide +kernel).trans (by exact bind17_y_086)))
                (merge P 87 88 89
                  (one P 87 (by exact (show word17yVector 87 = word17yData087 by decide +kernel).trans (by exact bind17_y_087)))
                  (one P 88 (by exact (show word17yVector 88 = word17yData088 by decide +kernel).trans (by exact bind17_y_088)))))
              (merge P 89 91 93
                (merge P 89 90 91
                  (one P 89 (by exact (show word17yVector 89 = word17yData089 by decide +kernel).trans (by exact bind17_y_089)))
                  (one P 90 (by exact (show word17yVector 90 = word17yData090 by decide +kernel).trans (by exact bind17_y_090))))
                (merge P 91 92 93
                  (one P 91 (by exact (show word17yVector 91 = word17yData091 by decide +kernel).trans (by exact bind17_y_091)))
                  (one P 92 (by exact (show word17yVector 92 = word17yData092 by decide +kernel).trans (by exact bind17_y_092)))))))
          (merge P 93 100 107
            (merge P 93 96 100
              (merge P 93 94 96
                (one P 93 (by exact (show word17yVector 93 = word17yData093 by decide +kernel).trans (by exact bind17_y_093)))
                (merge P 94 95 96
                  (one P 94 (by exact (show word17yVector 94 = word17yData094 by decide +kernel).trans (by exact bind17_y_094)))
                  (one P 95 (by exact (show word17yVector 95 = word17yData095 by decide +kernel).trans (by exact bind17_y_095)))))
              (merge P 96 98 100
                (merge P 96 97 98
                  (one P 96 (by exact (show word17yVector 96 = word17yData096 by decide +kernel).trans (by exact bind17_y_096)))
                  (one P 97 (by exact (show word17yVector 97 = word17yData097 by decide +kernel).trans (by exact bind17_y_097))))
                (merge P 98 99 100
                  (one P 98 (by exact (show word17yVector 98 = word17yData098 by decide +kernel).trans (by exact bind17_y_098)))
                  (one P 99 (by exact (show word17yVector 99 = word17yData099 by decide +kernel).trans (by exact bind17_y_099))))))
            (merge P 100 103 107
              (merge P 100 101 103
                (one P 100 (by exact (show word17yVector 100 = word17yData100 by decide +kernel).trans (by exact bind17_y_100)))
                (merge P 101 102 103
                  (one P 101 (by exact (show word17yVector 101 = word17yData101 by decide +kernel).trans (by exact bind17_y_101)))
                  (one P 102 (by exact (show word17yVector 102 = word17yData102 by decide +kernel).trans (by exact bind17_y_102)))))
              (merge P 103 105 107
                (merge P 103 104 105
                  (one P 103 (by exact (show word17yVector 103 = word17yData103 by decide +kernel).trans (by exact bind17_y_103)))
                  (one P 104 (by exact (show word17yVector 104 = word17yData104 by decide +kernel).trans (by exact bind17_y_104))))
                (merge P 105 106 107
                  (one P 105 (by exact (show word17yVector 105 = word17yData105 by decide +kernel).trans (by exact bind17_y_105)))
                  (one P 106 (by exact (show word17yVector 106 = word17yData106 by decide +kernel).trans (by exact bind17_y_106))))))))))

end Selection
