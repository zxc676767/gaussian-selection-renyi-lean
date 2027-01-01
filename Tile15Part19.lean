import Ball12Cover
import Tile12Check095
import Tile12Check096
import Tile12Check097
import Tile12Check098
import Tile12Check099

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_19 {i : ℕ} (hl : 95 ≤ i) (hu : i < 100) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root095,tile12_pass_095⟩
  · exact ⟨tile12root096,tile12_pass_096⟩
  · exact ⟨tile12root097,tile12_pass_097⟩
  · exact ⟨tile12root098,tile12_pass_098⟩
  · exact ⟨tile12root099,tile12_pass_099⟩

theorem tile15_values_19 {i j : ℕ} (h : Node12Site i j) (hl : 95 ≤ i) (hu : i < 100)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_19 hl hu) d

end Selection
