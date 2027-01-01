import Ball12Cover
import Tile12Check065
import Tile12Check066
import Tile12Check067
import Tile12Check068
import Tile12Check069

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_13 {i : ℕ} (hl : 65 ≤ i) (hu : i < 70) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root065,tile12_pass_065⟩
  · exact ⟨tile12root066,tile12_pass_066⟩
  · exact ⟨tile12root067,tile12_pass_067⟩
  · exact ⟨tile12root068,tile12_pass_068⟩
  · exact ⟨tile12root069,tile12_pass_069⟩

theorem tile15_values_13 {i j : ℕ} (h : Node12Site i j) (hl : 65 ≤ i) (hu : i < 70)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_13 hl hu) d

end Selection
