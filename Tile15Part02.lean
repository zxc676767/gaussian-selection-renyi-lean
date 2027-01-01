import Ball12Cover
import Tile12Check010
import Tile12Check011
import Tile12Check012
import Tile12Check013
import Tile12Check014

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_02 {i : ℕ} (hl : 10 ≤ i) (hu : i < 15) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root010,tile12_pass_010⟩
  · exact ⟨tile12root011,tile12_pass_011⟩
  · exact ⟨tile12root012,tile12_pass_012⟩
  · exact ⟨tile12root013,tile12_pass_013⟩
  · exact ⟨tile12root014,tile12_pass_014⟩

theorem tile15_values_02 {i j : ℕ} (h : Node12Site i j) (hl : 10 ≤ i) (hu : i < 15)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_02 hl hu) d

end Selection
