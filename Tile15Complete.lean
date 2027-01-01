import Tile15Part00
import Tile15Part01
import Tile15Part02
import Tile15Part03
import Tile15Part04
import Tile15Part05
import Tile15Part06
import Tile15Part07
import Tile15Part08
import Tile15Part09
import Tile15Part10
import Tile15Part11
import Tile15Part12
import Tile15Part13
import Tile15Part14
import Tile15Part15
import Tile15Part16
import Tile15Part17
import Tile15Part18
import Tile15Part19
import Tile15Part20
import Tile15Part21
import Tile15Part22

noncomputable section
namespace Selection

theorem tile15_complete : Node12Rounding := by
  apply tile12_rounding
  intro i hi
  by_cases h0 : i < 5
  · exact tile15_part_00 (by omega) h0
  by_cases h1 : i < 10
  · exact tile15_part_01 (by omega) h1
  by_cases h2 : i < 15
  · exact tile15_part_02 (by omega) h2
  by_cases h3 : i < 20
  · exact tile15_part_03 (by omega) h3
  by_cases h4 : i < 25
  · exact tile15_part_04 (by omega) h4
  by_cases h5 : i < 30
  · exact tile15_part_05 (by omega) h5
  by_cases h6 : i < 35
  · exact tile15_part_06 (by omega) h6
  by_cases h7 : i < 40
  · exact tile15_part_07 (by omega) h7
  by_cases h8 : i < 45
  · exact tile15_part_08 (by omega) h8
  by_cases h9 : i < 50
  · exact tile15_part_09 (by omega) h9
  by_cases h10 : i < 55
  · exact tile15_part_10 (by omega) h10
  by_cases h11 : i < 60
  · exact tile15_part_11 (by omega) h11
  by_cases h12 : i < 65
  · exact tile15_part_12 (by omega) h12
  by_cases h13 : i < 70
  · exact tile15_part_13 (by omega) h13
  by_cases h14 : i < 75
  · exact tile15_part_14 (by omega) h14
  by_cases h15 : i < 80
  · exact tile15_part_15 (by omega) h15
  by_cases h16 : i < 85
  · exact tile15_part_16 (by omega) h16
  by_cases h17 : i < 90
  · exact tile15_part_17 (by omega) h17
  by_cases h18 : i < 95
  · exact tile15_part_18 (by omega) h18
  by_cases h19 : i < 100
  · exact tile15_part_19 (by omega) h19
  by_cases h20 : i < 105
  · exact tile15_part_20 (by omega) h20
  by_cases h21 : i < 110
  · exact tile15_part_21 (by omega) h21
  exact tile15_part_22 (by omega) hi

end Selection
