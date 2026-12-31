import Cert8Chunk

/-! Closed panel tests for the first angular node. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_part_00 : cert8Triple 0 0 = cert8Stored 0 := by decide +kernel
theorem cert8_part_01 : cert8Triple 1 0 = cert8Stored 1 := by decide +kernel
theorem cert8_part_02 : cert8Triple 2 0 = cert8Stored 2 := by decide +kernel
theorem cert8_part_03 : cert8Triple 3 0 = cert8Stored 3 := by decide +kernel
theorem cert8_part_04 : cert8Triple 4 0 = cert8Stored 4 := by decide +kernel
theorem cert8_part_05 : cert8Triple 5 0 = cert8Stored 5 := by decide +kernel
theorem cert8_part_06 : cert8Triple 6 0 = cert8Stored 6 := by decide +kernel
theorem cert8_part_07 : cert8Triple 7 0 = cert8Stored 7 := by decide +kernel
theorem cert8_part_08 : cert8Triple 8 0 = cert8Stored 8 := by decide +kernel
theorem cert8_part_09 : cert8Triple 9 0 = cert8Stored 9 := by decide +kernel
theorem cert8_part_10 : cert8Triple 10 0 = cert8Stored 10 := by decide +kernel

end Selection
