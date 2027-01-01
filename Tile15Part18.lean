import Ball12Cover
import Tile12Check090
import Tile12Check091
import Tile12Check092
import Tile12Check093
import Tile12Check094

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_18 {i : ℕ} (hl : 90 ≤ i) (hu : i < 95) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root090,tile12_pass_090⟩
  · exact ⟨tile12root091,tile12_pass_091⟩
  · exact ⟨tile12root092,tile12_pass_092⟩
  · exact ⟨tile12root093,tile12_pass_093⟩
  · exact ⟨tile12root094,tile12_pass_094⟩

theorem tile15_values_18 {i j : ℕ} (h : Node12Site i j) (hl : 90 ≤ i) (hu : i < 95)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_18 hl hu) d

end Selection
