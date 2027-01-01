import Ball12Cover
import Tile12Check030
import Tile12Check031
import Tile12Check032
import Tile12Check033
import Tile12Check034

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_06 {i : ℕ} (hl : 30 ≤ i) (hu : i < 35) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root030,tile12_pass_030⟩
  · exact ⟨tile12root031,tile12_pass_031⟩
  · exact ⟨tile12root032,tile12_pass_032⟩
  · exact ⟨tile12root033,tile12_pass_033⟩
  · exact ⟨tile12root034,tile12_pass_034⟩

theorem tile15_values_06 {i j : ℕ} (h : Node12Site i j) (hl : 30 ≤ i) (hu : i < 35)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_06 hl hu) d

end Selection
