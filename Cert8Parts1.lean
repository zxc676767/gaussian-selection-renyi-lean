import Cert8Chunk

/-! Closed panel tests for the first angular node. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_part_11 : cert8Triple 11 0 = cert8Stored 11 := by decide +kernel
theorem cert8_part_12 : cert8Triple 12 0 = cert8Stored 12 := by decide +kernel
theorem cert8_part_13 : cert8Triple 13 0 = cert8Stored 13 := by decide +kernel
theorem cert8_part_14 : cert8Triple 14 0 = cert8Stored 14 := by decide +kernel
theorem cert8_part_15 : cert8Triple 15 0 = cert8Stored 15 := by decide +kernel
theorem cert8_part_16 : cert8Triple 16 0 = cert8Stored 16 := by decide +kernel
theorem cert8_part_17 : cert8Triple 17 0 = cert8Stored 17 := by decide +kernel
theorem cert8_part_18 : cert8Triple 18 0 = cert8Stored 18 := by decide +kernel
theorem cert8_part_19 : cert8Triple 19 0 = cert8Stored 19 := by decide +kernel
theorem cert8_part_20 : cert8Triple 20 0 = cert8Stored 20 := by decide +kernel
theorem cert8_part_21 : cert8Triple 21 0 = cert8Stored 21 := by decide +kernel

end Selection
