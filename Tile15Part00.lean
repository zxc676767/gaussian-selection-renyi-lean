import Ball12Cover
import Tile12Check000
import Tile12Check001
import Tile12Check002
import Tile12Check003
import Tile12Check004

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_00 {i : ℕ} (hl : 0 ≤ i) (hu : i < 5) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root000,tile12_pass_000⟩
  · exact ⟨tile12root001,tile12_pass_001⟩
  · exact ⟨tile12root002,tile12_pass_002⟩
  · exact ⟨tile12root003,tile12_pass_003⟩
  · exact ⟨tile12root004,tile12_pass_004⟩

theorem tile15_values_00 {i j : ℕ} (h : Node12Site i j) (hl : 0 ≤ i) (hu : i < 5)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_00 hl hu) d

end Selection
