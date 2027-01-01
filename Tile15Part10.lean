import Ball12Cover
import Tile12Check050
import Tile12Check051
import Tile12Check052
import Tile12Check053
import Tile12Check054

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_10 {i : ℕ} (hl : 50 ≤ i) (hu : i < 55) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root050,tile12_pass_050⟩
  · exact ⟨tile12root051,tile12_pass_051⟩
  · exact ⟨tile12root052,tile12_pass_052⟩
  · exact ⟨tile12root053,tile12_pass_053⟩
  · exact ⟨tile12root054,tile12_pass_054⟩

theorem tile15_values_10 {i j : ℕ} (h : Node12Site i j) (hl : 50 ≤ i) (hu : i < 55)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_10 hl hu) d

end Selection
