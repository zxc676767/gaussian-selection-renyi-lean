import Ball12Cover
import Tile12Check105
import Tile12Check106
import Tile12Check107
import Tile12Check108
import Tile12Check109

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_21 {i : ℕ} (hl : 105 ≤ i) (hu : i < 110) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root105,tile12_pass_105⟩
  · exact ⟨tile12root106,tile12_pass_106⟩
  · exact ⟨tile12root107,tile12_pass_107⟩
  · exact ⟨tile12root108,tile12_pass_108⟩
  · exact ⟨tile12root109,tile12_pass_109⟩

theorem tile15_values_21 {i j : ℕ} (h : Node12Site i j) (hl : 105 ≤ i) (hu : i < 110)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_21 hl hu) d

end Selection
