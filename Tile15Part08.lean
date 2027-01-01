import Ball12Cover
import Tile12Check040
import Tile12Check041
import Tile12Check042
import Tile12Check043
import Tile12Check044

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_08 {i : ℕ} (hl : 40 ≤ i) (hu : i < 45) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root040,tile12_pass_040⟩
  · exact ⟨tile12root041,tile12_pass_041⟩
  · exact ⟨tile12root042,tile12_pass_042⟩
  · exact ⟨tile12root043,tile12_pass_043⟩
  · exact ⟨tile12root044,tile12_pass_044⟩

theorem tile15_values_08 {i j : ℕ} (h : Node12Site i j) (hl : 40 ≤ i) (hu : i < 45)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_08 hl hu) d

end Selection
