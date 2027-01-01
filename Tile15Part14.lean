import Ball12Cover
import Tile12Check070
import Tile12Check071
import Tile12Check072
import Tile12Check073
import Tile12Check074

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_14 {i : ℕ} (hl : 70 ≤ i) (hu : i < 75) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root070,tile12_pass_070⟩
  · exact ⟨tile12root071,tile12_pass_071⟩
  · exact ⟨tile12root072,tile12_pass_072⟩
  · exact ⟨tile12root073,tile12_pass_073⟩
  · exact ⟨tile12root074,tile12_pass_074⟩

theorem tile15_values_14 {i j : ℕ} (h : Node12Site i j) (hl : 70 ≤ i) (hu : i < 75)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_14 hl hu) d

end Selection
