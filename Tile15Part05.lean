import Ball12Cover
import Tile12Check025
import Tile12Check026
import Tile12Check027
import Tile12Check028
import Tile12Check029

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_05 {i : ℕ} (hl : 25 ≤ i) (hu : i < 30) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root025,tile12_pass_025⟩
  · exact ⟨tile12root026,tile12_pass_026⟩
  · exact ⟨tile12root027,tile12_pass_027⟩
  · exact ⟨tile12root028,tile12_pass_028⟩
  · exact ⟨tile12root029,tile12_pass_029⟩

theorem tile15_values_05 {i j : ℕ} (h : Node12Site i j) (hl : 25 ≤ i) (hu : i < 30)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_05 hl hu) d

end Selection
