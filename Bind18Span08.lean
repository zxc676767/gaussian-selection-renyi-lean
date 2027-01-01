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

theorem bind18_span_08 : ∀ i, 0 ≤ i → i < 107 → word17nyVector i = pack17Right (fx17Filled bind17A (-dot17Shift i)) := by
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
  let P := fun i : ℕ => word17nyVector i = pack17Right (fx17Filled bind17A (-dot17Shift i))
  exact
    (merge P 0 53 107
      (merge P 0 26 53
        (merge P 0 13 26
          (merge P 0 6 13
            (merge P 0 3 6
              (merge P 0 1 3
                (one P 0 (by exact (show word17nyVector 0 = word17nyData000 by decide +kernel).trans (by exact bind17_ny_000)))
                (merge P 1 2 3
                  (one P 1 (by exact (show word17nyVector 1 = word17nyData001 by decide +kernel).trans (by exact bind17_ny_001)))
                  (one P 2 (by exact (show word17nyVector 2 = word17nyData002 by decide +kernel).trans (by exact bind17_ny_002)))))
              (merge P 3 4 6
                (one P 3 (by exact (show word17nyVector 3 = word17nyData003 by decide +kernel).trans (by exact bind17_ny_003)))
                (merge P 4 5 6
                  (one P 4 (by exact (show word17nyVector 4 = word17nyData004 by decide +kernel).trans (by exact bind17_ny_004)))
                  (one P 5 (by exact (show word17nyVector 5 = word17nyData005 by decide +kernel).trans (by exact bind17_ny_005))))))
            (merge P 6 9 13
              (merge P 6 7 9
                (one P 6 (by exact (show word17nyVector 6 = word17nyData006 by decide +kernel).trans (by exact bind17_ny_006)))
                (merge P 7 8 9
                  (one P 7 (by exact (show word17nyVector 7 = word17nyData007 by decide +kernel).trans (by exact bind17_ny_007)))
                  (one P 8 (by exact (show word17nyVector 8 = word17nyData008 by decide +kernel).trans (by exact bind17_ny_008)))))
              (merge P 9 11 13
                (merge P 9 10 11
                  (one P 9 (by exact (show word17nyVector 9 = word17nyData009 by decide +kernel).trans (by exact bind17_ny_009)))
                  (one P 10 (by exact (show word17nyVector 10 = word17nyData010 by decide +kernel).trans (by exact bind17_ny_010))))
                (merge P 11 12 13
                  (one P 11 (by exact (show word17nyVector 11 = word17nyData011 by decide +kernel).trans (by exact bind17_ny_011)))
                  (one P 12 (by exact (show word17nyVector 12 = word17nyData012 by decide +kernel).trans (by exact bind17_ny_012)))))))
          (merge P 13 19 26
            (merge P 13 16 19
              (merge P 13 14 16
                (one P 13 (by exact (show word17nyVector 13 = word17nyData013 by decide +kernel).trans (by exact bind17_ny_013)))
                (merge P 14 15 16
                  (one P 14 (by exact (show word17nyVector 14 = word17nyData014 by decide +kernel).trans (by exact bind17_ny_014)))
                  (one P 15 (by exact (show word17nyVector 15 = word17nyData015 by decide +kernel).trans (by exact bind17_ny_015)))))
              (merge P 16 17 19
                (one P 16 (by exact (show word17nyVector 16 = word17nyData016 by decide +kernel).trans (by exact bind17_ny_016)))
                (merge P 17 18 19
                  (one P 17 (by exact (show word17nyVector 17 = word17nyData017 by decide +kernel).trans (by exact bind17_ny_017)))
                  (one P 18 (by exact (show word17nyVector 18 = word17nyData018 by decide +kernel).trans (by exact bind17_ny_018))))))
            (merge P 19 22 26
              (merge P 19 20 22
                (one P 19 (by exact (show word17nyVector 19 = word17nyData019 by decide +kernel).trans (by exact bind17_ny_019)))
                (merge P 20 21 22
                  (one P 20 (by exact (show word17nyVector 20 = word17nyData020 by decide +kernel).trans (by exact bind17_ny_020)))
                  (one P 21 (by exact (show word17nyVector 21 = word17nyData021 by decide +kernel).trans (by exact bind17_ny_021)))))
              (merge P 22 24 26
                (merge P 22 23 24
                  (one P 22 (by exact (show word17nyVector 22 = word17nyData022 by decide +kernel).trans (by exact bind17_ny_022)))
                  (one P 23 (by exact (show word17nyVector 23 = word17nyData023 by decide +kernel).trans (by exact bind17_ny_023))))
                (merge P 24 25 26
                  (one P 24 (by exact (show word17nyVector 24 = word17nyData024 by decide +kernel).trans (by exact bind17_ny_024)))
                  (one P 25 (by exact (show word17nyVector 25 = word17nyData025 by decide +kernel).trans (by exact bind17_ny_025))))))))
        (merge P 26 39 53
          (merge P 26 32 39
            (merge P 26 29 32
              (merge P 26 27 29
                (one P 26 (by exact (show word17nyVector 26 = word17nyData026 by decide +kernel).trans (by exact bind17_ny_026)))
                (merge P 27 28 29
                  (one P 27 (by exact (show word17nyVector 27 = word17nyData027 by decide +kernel).trans (by exact bind17_ny_027)))
                  (one P 28 (by exact (show word17nyVector 28 = word17nyData028 by decide +kernel).trans (by exact bind17_ny_028)))))
              (merge P 29 30 32
                (one P 29 (by exact (show word17nyVector 29 = word17nyData029 by decide +kernel).trans (by exact bind17_ny_029)))
                (merge P 30 31 32
                  (one P 30 (by exact (show word17nyVector 30 = word17nyData030 by decide +kernel).trans (by exact bind17_ny_030)))
                  (one P 31 (by exact (show word17nyVector 31 = word17nyData031 by decide +kernel).trans (by exact bind17_ny_031))))))
            (merge P 32 35 39
              (merge P 32 33 35
                (one P 32 (by exact (show word17nyVector 32 = word17nyData032 by decide +kernel).trans (by exact bind17_ny_032)))
                (merge P 33 34 35
                  (one P 33 (by exact (show word17nyVector 33 = word17nyData033 by decide +kernel).trans (by exact bind17_ny_033)))
                  (one P 34 (by exact (show word17nyVector 34 = word17nyData034 by decide +kernel).trans (by exact bind17_ny_034)))))
              (merge P 35 37 39
                (merge P 35 36 37
                  (one P 35 (by exact (show word17nyVector 35 = word17nyData035 by decide +kernel).trans (by exact bind17_ny_035)))
                  (one P 36 (by exact (show word17nyVector 36 = word17nyData036 by decide +kernel).trans (by exact bind17_ny_036))))
                (merge P 37 38 39
                  (one P 37 (by exact (show word17nyVector 37 = word17nyData037 by decide +kernel).trans (by exact bind17_ny_037)))
                  (one P 38 (by exact (show word17nyVector 38 = word17nyData038 by decide +kernel).trans (by exact bind17_ny_038)))))))
          (merge P 39 46 53
            (merge P 39 42 46
              (merge P 39 40 42
                (one P 39 (by exact (show word17nyVector 39 = word17nyData039 by decide +kernel).trans (by exact bind17_ny_039)))
                (merge P 40 41 42
                  (one P 40 (by exact (show word17nyVector 40 = word17nyData040 by decide +kernel).trans (by exact bind17_ny_040)))
                  (one P 41 (by exact (show word17nyVector 41 = word17nyData041 by decide +kernel).trans (by exact bind17_ny_041)))))
              (merge P 42 44 46
                (merge P 42 43 44
                  (one P 42 (by exact (show word17nyVector 42 = word17nyData042 by decide +kernel).trans (by exact bind17_ny_042)))
                  (one P 43 (by exact (show word17nyVector 43 = word17nyData043 by decide +kernel).trans (by exact bind17_ny_043))))
                (merge P 44 45 46
                  (one P 44 (by exact (show word17nyVector 44 = word17nyData044 by decide +kernel).trans (by exact bind17_ny_044)))
                  (one P 45 (by exact (show word17nyVector 45 = word17nyData045 by decide +kernel).trans (by exact bind17_ny_045))))))
            (merge P 46 49 53
              (merge P 46 47 49
                (one P 46 (by exact (show word17nyVector 46 = word17nyData046 by decide +kernel).trans (by exact bind17_ny_046)))
                (merge P 47 48 49
                  (one P 47 (by exact (show word17nyVector 47 = word17nyData047 by decide +kernel).trans (by exact bind17_ny_047)))
                  (one P 48 (by exact (show word17nyVector 48 = word17nyData048 by decide +kernel).trans (by exact bind17_ny_048)))))
              (merge P 49 51 53
                (merge P 49 50 51
                  (one P 49 (by exact (show word17nyVector 49 = word17nyData049 by decide +kernel).trans (by exact bind17_ny_049)))
                  (one P 50 (by exact (show word17nyVector 50 = word17nyData050 by decide +kernel).trans (by exact bind17_ny_050))))
                (merge P 51 52 53
                  (one P 51 (by exact (show word17nyVector 51 = word17nyData051 by decide +kernel).trans (by exact bind17_ny_051)))
                  (one P 52 (by exact (show word17nyVector 52 = word17nyData052 by decide +kernel).trans (by exact bind17_ny_052)))))))))
      (merge P 53 80 107
        (merge P 53 66 80
          (merge P 53 59 66
            (merge P 53 56 59
              (merge P 53 54 56
                (one P 53 (by exact (show word17nyVector 53 = word17nyData053 by decide +kernel).trans (by exact bind17_ny_053)))
                (merge P 54 55 56
                  (one P 54 (by exact (show word17nyVector 54 = word17nyData054 by decide +kernel).trans (by exact bind17_ny_054)))
                  (one P 55 (by exact (show word17nyVector 55 = word17nyData055 by decide +kernel).trans (by exact bind17_ny_055)))))
              (merge P 56 57 59
                (one P 56 (by exact (show word17nyVector 56 = word17nyData056 by decide +kernel).trans (by exact bind17_ny_056)))
                (merge P 57 58 59
                  (one P 57 (by exact (show word17nyVector 57 = word17nyData057 by decide +kernel).trans (by exact bind17_ny_057)))
                  (one P 58 (by exact (show word17nyVector 58 = word17nyData058 by decide +kernel).trans (by exact bind17_ny_058))))))
            (merge P 59 62 66
              (merge P 59 60 62
                (one P 59 (by exact (show word17nyVector 59 = word17nyData059 by decide +kernel).trans (by exact bind17_ny_059)))
                (merge P 60 61 62
                  (one P 60 (by exact (show word17nyVector 60 = word17nyData060 by decide +kernel).trans (by exact bind17_ny_060)))
                  (one P 61 (by exact (show word17nyVector 61 = word17nyData061 by decide +kernel).trans (by exact bind17_ny_061)))))
              (merge P 62 64 66
                (merge P 62 63 64
                  (one P 62 (by exact (show word17nyVector 62 = word17nyData062 by decide +kernel).trans (by exact bind17_ny_062)))
                  (one P 63 (by exact (show word17nyVector 63 = word17nyData063 by decide +kernel).trans (by exact bind17_ny_063))))
                (merge P 64 65 66
                  (one P 64 (by exact (show word17nyVector 64 = word17nyData064 by decide +kernel).trans (by exact bind17_ny_064)))
                  (one P 65 (by exact (show word17nyVector 65 = word17nyData065 by decide +kernel).trans (by exact bind17_ny_065)))))))
          (merge P 66 73 80
            (merge P 66 69 73
              (merge P 66 67 69
                (one P 66 (by exact (show word17nyVector 66 = word17nyData066 by decide +kernel).trans (by exact bind17_ny_066)))
                (merge P 67 68 69
                  (one P 67 (by exact (show word17nyVector 67 = word17nyData067 by decide +kernel).trans (by exact bind17_ny_067)))
                  (one P 68 (by exact (show word17nyVector 68 = word17nyData068 by decide +kernel).trans (by exact bind17_ny_068)))))
              (merge P 69 71 73
                (merge P 69 70 71
                  (one P 69 (by exact (show word17nyVector 69 = word17nyData069 by decide +kernel).trans (by exact bind17_ny_069)))
                  (one P 70 (by exact (show word17nyVector 70 = word17nyData070 by decide +kernel).trans (by exact bind17_ny_070))))
                (merge P 71 72 73
                  (one P 71 (by exact (show word17nyVector 71 = word17nyData071 by decide +kernel).trans (by exact bind17_ny_071)))
                  (one P 72 (by exact (show word17nyVector 72 = word17nyData072 by decide +kernel).trans (by exact bind17_ny_072))))))
            (merge P 73 76 80
              (merge P 73 74 76
                (one P 73 (by exact (show word17nyVector 73 = word17nyData073 by decide +kernel).trans (by exact bind17_ny_073)))
                (merge P 74 75 76
                  (one P 74 (by exact (show word17nyVector 74 = word17nyData074 by decide +kernel).trans (by exact bind17_ny_074)))
                  (one P 75 (by exact (show word17nyVector 75 = word17nyData075 by decide +kernel).trans (by exact bind17_ny_075)))))
              (merge P 76 78 80
                (merge P 76 77 78
                  (one P 76 (by exact (show word17nyVector 76 = word17nyData076 by decide +kernel).trans (by exact bind17_ny_076)))
                  (one P 77 (by exact (show word17nyVector 77 = word17nyData077 by decide +kernel).trans (by exact bind17_ny_077))))
                (merge P 78 79 80
                  (one P 78 (by exact (show word17nyVector 78 = word17nyData078 by decide +kernel).trans (by exact bind17_ny_078)))
                  (one P 79 (by exact (show word17nyVector 79 = word17nyData079 by decide +kernel).trans (by exact bind17_ny_079))))))))
        (merge P 80 93 107
          (merge P 80 86 93
            (merge P 80 83 86
              (merge P 80 81 83
                (one P 80 (by exact (show word17nyVector 80 = word17nyData080 by decide +kernel).trans (by exact bind17_ny_080)))
                (merge P 81 82 83
                  (one P 81 (by exact (show word17nyVector 81 = word17nyData081 by decide +kernel).trans (by exact bind17_ny_081)))
                  (one P 82 (by exact (show word17nyVector 82 = word17nyData082 by decide +kernel).trans (by exact bind17_ny_082)))))
              (merge P 83 84 86
                (one P 83 (by exact (show word17nyVector 83 = word17nyData083 by decide +kernel).trans (by exact bind17_ny_083)))
                (merge P 84 85 86
                  (one P 84 (by exact (show word17nyVector 84 = word17nyData084 by decide +kernel).trans (by exact bind17_ny_084)))
                  (one P 85 (by exact (show word17nyVector 85 = word17nyData085 by decide +kernel).trans (by exact bind17_ny_085))))))
            (merge P 86 89 93
              (merge P 86 87 89
                (one P 86 (by exact (show word17nyVector 86 = word17nyData086 by decide +kernel).trans (by exact bind17_ny_086)))
                (merge P 87 88 89
                  (one P 87 (by exact (show word17nyVector 87 = word17nyData087 by decide +kernel).trans (by exact bind17_ny_087)))
                  (one P 88 (by exact (show word17nyVector 88 = word17nyData088 by decide +kernel).trans (by exact bind17_ny_088)))))
              (merge P 89 91 93
                (merge P 89 90 91
                  (one P 89 (by exact (show word17nyVector 89 = word17nyData089 by decide +kernel).trans (by exact bind17_ny_089)))
                  (one P 90 (by exact (show word17nyVector 90 = word17nyData090 by decide +kernel).trans (by exact bind17_ny_090))))
                (merge P 91 92 93
                  (one P 91 (by exact (show word17nyVector 91 = word17nyData091 by decide +kernel).trans (by exact bind17_ny_091)))
                  (one P 92 (by exact (show word17nyVector 92 = word17nyData092 by decide +kernel).trans (by exact bind17_ny_092)))))))
          (merge P 93 100 107
            (merge P 93 96 100
              (merge P 93 94 96
                (one P 93 (by exact (show word17nyVector 93 = word17nyData093 by decide +kernel).trans (by exact bind17_ny_093)))
                (merge P 94 95 96
                  (one P 94 (by exact (show word17nyVector 94 = word17nyData094 by decide +kernel).trans (by exact bind17_ny_094)))
                  (one P 95 (by exact (show word17nyVector 95 = word17nyData095 by decide +kernel).trans (by exact bind17_ny_095)))))
              (merge P 96 98 100
                (merge P 96 97 98
                  (one P 96 (by exact (show word17nyVector 96 = word17nyData096 by decide +kernel).trans (by exact bind17_ny_096)))
                  (one P 97 (by exact (show word17nyVector 97 = word17nyData097 by decide +kernel).trans (by exact bind17_ny_097))))
                (merge P 98 99 100
                  (one P 98 (by exact (show word17nyVector 98 = word17nyData098 by decide +kernel).trans (by exact bind17_ny_098)))
                  (one P 99 (by exact (show word17nyVector 99 = word17nyData099 by decide +kernel).trans (by exact bind17_ny_099))))))
            (merge P 100 103 107
              (merge P 100 101 103
                (one P 100 (by exact (show word17nyVector 100 = word17nyData100 by decide +kernel).trans (by exact bind17_ny_100)))
                (merge P 101 102 103
                  (one P 101 (by exact (show word17nyVector 101 = word17nyData101 by decide +kernel).trans (by exact bind17_ny_101)))
                  (one P 102 (by exact (show word17nyVector 102 = word17nyData102 by decide +kernel).trans (by exact bind17_ny_102)))))
              (merge P 103 105 107
                (merge P 103 104 105
                  (one P 103 (by exact (show word17nyVector 103 = word17nyData103 by decide +kernel).trans (by exact bind17_ny_103)))
                  (one P 104 (by exact (show word17nyVector 104 = word17nyData104 by decide +kernel).trans (by exact bind17_ny_104))))
                (merge P 105 106 107
                  (one P 105 (by exact (show word17nyVector 105 = word17nyData105 by decide +kernel).trans (by exact bind17_ny_105)))
                  (one P 106 (by exact (show word17nyVector 106 = word17nyData106 by decide +kernel).trans (by exact bind17_ny_106))))))))))

end Selection
