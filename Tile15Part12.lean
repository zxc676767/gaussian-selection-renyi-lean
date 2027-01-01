import Ball12Cover
import Tile12Check060
import Tile12Check061
import Tile12Check062
import Tile12Check063
import Tile12Check064

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_12 {i : ℕ} (hl : 60 ≤ i) (hu : i < 65) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root060,tile12_pass_060⟩
  · exact ⟨tile12root061,tile12_pass_061⟩
  · exact ⟨tile12root062,tile12_pass_062⟩
  · exact ⟨tile12root063,tile12_pass_063⟩
  · exact ⟨tile12root064,tile12_pass_064⟩

theorem tile15_values_12 {i j : ℕ} (h : Node12Site i j) (hl : 60 ≤ i) (hu : i < 65)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_12 hl hu) d

end Selection
