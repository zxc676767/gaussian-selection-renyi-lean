import Ball12Cover
import Tile12Check020
import Tile12Check021
import Tile12Check022
import Tile12Check023
import Tile12Check024

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_04 {i : ℕ} (hl : 20 ≤ i) (hu : i < 25) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root020,tile12_pass_020⟩
  · exact ⟨tile12root021,tile12_pass_021⟩
  · exact ⟨tile12root022,tile12_pass_022⟩
  · exact ⟨tile12root023,tile12_pass_023⟩
  · exact ⟨tile12root024,tile12_pass_024⟩

theorem tile15_values_04 {i j : ℕ} (h : Node12Site i j) (hl : 20 ≤ i) (hu : i < 25)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_04 hl hu) d

end Selection
