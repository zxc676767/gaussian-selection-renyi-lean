import Ball12Cover
import Tile12Check080
import Tile12Check081
import Tile12Check082
import Tile12Check083
import Tile12Check084

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_16 {i : ℕ} (hl : 80 ≤ i) (hu : i < 85) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root080,tile12_pass_080⟩
  · exact ⟨tile12root081,tile12_pass_081⟩
  · exact ⟨tile12root082,tile12_pass_082⟩
  · exact ⟨tile12root083,tile12_pass_083⟩
  · exact ⟨tile12root084,tile12_pass_084⟩

theorem tile15_values_16 {i j : ℕ} (h : Node12Site i j) (hl : 80 ≤ i) (hu : i < 85)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_16 hl hu) d

end Selection
