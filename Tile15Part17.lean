import Ball12Cover
import Tile12Check085
import Tile12Check086
import Tile12Check087
import Tile12Check088
import Tile12Check089

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_17 {i : ℕ} (hl : 85 ≤ i) (hu : i < 90) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root085,tile12_pass_085⟩
  · exact ⟨tile12root086,tile12_pass_086⟩
  · exact ⟨tile12root087,tile12_pass_087⟩
  · exact ⟨tile12root088,tile12_pass_088⟩
  · exact ⟨tile12root089,tile12_pass_089⟩

theorem tile15_values_17 {i j : ℕ} (h : Node12Site i j) (hl : 85 ≤ i) (hu : i < 90)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_17 hl hu) d

end Selection
