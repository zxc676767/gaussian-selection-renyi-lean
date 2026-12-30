import Sharp10Reuse
import Sharp10Block00

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

def sharp10StoredK : Cert8Box := (827309389611807522737557747001323071982833421271933176708635234335918421201829118692996799999999997, 827309389612490422102836342933916966210591820412242280266523347546329467505981647240682350000000006)

theorem sharp10_known_K : sharp10Ki = sharp10StoredK :=
  sharp10_reuse_K sharp10_point_000 sharp10_point_001 (by decide +kernel)

theorem sharp10_R_00 : Sharp10Check (sharp10Ri 0) (sharp10Ri 1) :=
  sharp10_reuse sharp10_known_K sharp10_point_002 sharp10_point_003 (by decide +kernel)

theorem sharp10_first_edge : Sharp10Edge (sharp10Right 0) (sharp10Right 1) :=
  sharp10_check (sharp10_Ri _) (sharp10_Ri _) sharp10_R_00

theorem sharp10_first_cell : ∀ t ∈ Set.Icc (0.0003:ℝ) 0.00033, 0 ≤ sharp10F t := by
  have he : Set.Icc (0.0003:ℝ) 0.00033 = Set.Icc (sharp10Right 0) (sharp10Right 1) := by
    norm_num [sharp10Right]
  rw [he]
  exact sharp10_edge sharp10_first_edge

end Selection
