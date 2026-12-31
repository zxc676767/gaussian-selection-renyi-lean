import Cert8Chunk

/-! Closed panel tests for the first angular node. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_part_22 : cert8Triple 22 0 = cert8Stored 22 := by decide +kernel
theorem cert8_part_23 : cert8Triple 23 0 = cert8Stored 23 := by decide +kernel
theorem cert8_part_24 : cert8Triple 24 0 = cert8Stored 24 := by decide +kernel
theorem cert8_part_25 : cert8Triple 25 0 = cert8Stored 25 := by decide +kernel
theorem cert8_part_26 : cert8Triple 26 0 = cert8Stored 26 := by decide +kernel
theorem cert8_part_27 : cert8Triple 27 0 = cert8Stored 27 := by decide +kernel
theorem cert8_part_28 : cert8Triple 28 0 = cert8Stored 28 := by decide +kernel
theorem cert8_part_29 : cert8Triple 29 0 = cert8Stored 29 := by decide +kernel
theorem cert8_part_30 : cert8Triple 30 0 = cert8Stored 30 := by decide +kernel
theorem cert8_part_31 : cert8Triple 31 0 = cert8Stored 31 := by decide +kernel
theorem cert8_part_32 : cert8Triple 32 0 = cert8Stored 32 := by decide +kernel

end Selection
