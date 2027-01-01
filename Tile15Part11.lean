import Ball12Cover
import Tile12Check055
import Tile12Check056
import Tile12Check057
import Tile12Check058
import Tile12Check059

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_11 {i : ℕ} (hl : 55 ≤ i) (hu : i < 60) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root055,tile12_pass_055⟩
  · exact ⟨tile12root056,tile12_pass_056⟩
  · exact ⟨tile12root057,tile12_pass_057⟩
  · exact ⟨tile12root058,tile12_pass_058⟩
  · exact ⟨tile12root059,tile12_pass_059⟩

theorem tile15_values_11 {i j : ℕ} (h : Node12Site i j) (hl : 55 ≤ i) (hu : i < 60)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_11 hl hu) d

end Selection
