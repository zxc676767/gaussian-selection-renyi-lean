import Cert8Chunk

/-! Closed panel tests for the first angular node. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_part_33 : cert8Triple 33 0 = cert8Stored 33 := by decide +kernel
theorem cert8_part_34 : cert8Triple 34 0 = cert8Stored 34 := by decide +kernel
theorem cert8_part_35 : cert8Triple 35 0 = cert8Stored 35 := by decide +kernel
theorem cert8_part_36 : cert8Triple 36 0 = cert8Stored 36 := by decide +kernel
theorem cert8_part_37 : cert8Triple 37 0 = cert8Stored 37 := by decide +kernel
theorem cert8_part_38 : cert8Triple 38 0 = cert8Stored 38 := by decide +kernel
theorem cert8_part_39 : cert8Triple 39 0 = cert8Stored 39 := by decide +kernel
theorem cert8_part_40 : cert8Triple 40 0 = cert8Stored 40 := by decide +kernel
theorem cert8_part_41 : cert8Triple 41 0 = cert8Stored 41 := by decide +kernel
theorem cert8_part_42 : cert8Triple 42 0 = cert8Stored 42 := by decide +kernel
theorem cert8_part_43 : cert8Triple 43 0 = cert8Stored 43 := by decide +kernel

end Selection
