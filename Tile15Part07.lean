import Ball12Cover
import Tile12Check035
import Tile12Check036
import Tile12Check037
import Tile12Check038
import Tile12Check039

noncomputable section
namespace Selection

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem tile15_part_07 {i : ℕ} (hl : 35 ≤ i) (hu : i < 40) : Tile12Verified i := by
  interval_cases i
  · exact ⟨tile12root035,tile12_pass_035⟩
  · exact ⟨tile12root036,tile12_pass_036⟩
  · exact ⟨tile12root037,tile12_pass_037⟩
  · exact ⟨tile12root038,tile12_pass_038⟩
  · exact ⟨tile12root039,tile12_pass_039⟩

theorem tile15_values_07 {i j : ℕ} (h : Node12Site i j) (hl : 35 ≤ i) (hu : i < 40)
    (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 :=
  tile12_bound h (tile15_part_07 hl hu) d

end Selection
