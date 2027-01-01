import Ball12Cover
import Tile12Check110
import Tile12Check111
import Tile12Check112
import Tile12Check113
import Tile12Check114

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_22 {i : ℕ} (hl : 110 ≤ i) (hu : i < 115) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root110,tile12_pass_110⟩
  · exact ⟨tile12root111,tile12_pass_111⟩
  · exact ⟨tile12root112,tile12_pass_112⟩
  · exact ⟨tile12root113,tile12_pass_113⟩
  · exact ⟨tile12root114,tile12_pass_114⟩

theorem tile15_values_22 {i j : ℕ} (h : Node12Site i j) (hl : 110 ≤ i) (hu : i < 115)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_22 hl hu) d

end Selection
