import Ball12Cover
import Tile12Check045
import Tile12Check046
import Tile12Check047
import Tile12Check048
import Tile12Check049

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_09 {i : ℕ} (hl : 45 ≤ i) (hu : i < 50) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root045,tile12_pass_045⟩
  · exact ⟨tile12root046,tile12_pass_046⟩
  · exact ⟨tile12root047,tile12_pass_047⟩
  · exact ⟨tile12root048,tile12_pass_048⟩
  · exact ⟨tile12root049,tile12_pass_049⟩

theorem tile15_values_09 {i j : ℕ} (h : Node12Site i j) (hl : 45 ≤ i) (hu : i < 50)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_09 hl hu) d

end Selection
