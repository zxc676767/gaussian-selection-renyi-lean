import Ball12Cover
import Tile12Check015
import Tile12Check016
import Tile12Check017
import Tile12Check018
import Tile12Check019

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_03 {i : ℕ} (hl : 15 ≤ i) (hu : i < 20) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root015,tile12_pass_015⟩
  · exact ⟨tile12root016,tile12_pass_016⟩
  · exact ⟨tile12root017,tile12_pass_017⟩
  · exact ⟨tile12root018,tile12_pass_018⟩
  · exact ⟨tile12root019,tile12_pass_019⟩

theorem tile15_values_03 {i j : ℕ} (h : Node12Site i j) (hl : 15 ≤ i) (hu : i < 20)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_03 hl hu) d

end Selection
