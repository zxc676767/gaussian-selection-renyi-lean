import Ball12Cover
import Tile12Check005
import Tile12Check006
import Tile12Check007
import Tile12Check008
import Tile12Check009

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_01 {i : ℕ} (hl : 5 ≤ i) (hu : i < 10) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root005,tile12_pass_005⟩
  · exact ⟨tile12root006,tile12_pass_006⟩
  · exact ⟨tile12root007,tile12_pass_007⟩
  · exact ⟨tile12root008,tile12_pass_008⟩
  · exact ⟨tile12root009,tile12_pass_009⟩

theorem tile15_values_01 {i j : ℕ} (h : Node12Site i j) (hl : 5 ≤ i) (hu : i < 10)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_01 hl hu) d

end Selection
