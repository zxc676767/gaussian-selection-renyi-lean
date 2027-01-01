import Ball12Cover
import Tile12Check075
import Tile12Check076
import Tile12Check077
import Tile12Check078
import Tile12Check079

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_15 {i : ℕ} (hl : 75 ≤ i) (hu : i < 80) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root075,tile12_pass_075⟩
  · exact ⟨tile12root076,tile12_pass_076⟩
  · exact ⟨tile12root077,tile12_pass_077⟩
  · exact ⟨tile12root078,tile12_pass_078⟩
  · exact ⟨tile12root079,tile12_pass_079⟩

theorem tile15_values_15 {i j : ℕ} (h : Node12Site i j) (hl : 75 ≤ i) (hu : i < 80)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_15 hl hu) d

end Selection
