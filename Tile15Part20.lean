import Ball12Cover
import Tile12Check100
import Tile12Check101
import Tile12Check102
import Tile12Check103
import Tile12Check104

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_20 {i : ℕ} (hl : 100 ≤ i) (hu : i < 105) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root100,tile12_pass_100⟩
  · exact ⟨tile12root101,tile12_pass_101⟩
  · exact ⟨tile12root102,tile12_pass_102⟩
  · exact ⟨tile12root103,tile12_pass_103⟩
  · exact ⟨tile12root104,tile12_pass_104⟩

theorem tile15_values_20 {i j : ℕ} (h : Node12Site i j) (hl : 100 ≤ i) (hu : i < 105)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_20 hl hu) d

end Selection
