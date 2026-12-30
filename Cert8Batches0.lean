import Cert8Atlas

/-! Kernel reduction of the local residual certificates. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem cert8_batch_00 : cert8Batch cert8Atlas 0 32 = true := by decide +kernel
theorem cert8_batch_01 : cert8Batch cert8Atlas 32 32 = true := by decide +kernel
theorem cert8_batch_02 : cert8Batch cert8Atlas 64 32 = true := by decide +kernel
theorem cert8_batch_03 : cert8Batch cert8Atlas 96 32 = true := by decide +kernel
theorem cert8_batch_04 : cert8Batch cert8Atlas 128 32 = true := by decide +kernel
theorem cert8_batch_05 : cert8Batch cert8Atlas 160 32 = true := by decide +kernel
theorem cert8_batch_06 : cert8Batch cert8Atlas 192 32 = true := by decide +kernel
theorem cert8_batch_07 : cert8Batch cert8Atlas 224 32 = true := by decide +kernel
theorem cert8_batch_08 : cert8Batch cert8Atlas 256 32 = true := by decide +kernel
theorem cert8_batch_09 : cert8Batch cert8Atlas 288 32 = true := by decide +kernel
theorem cert8_batch_10 : cert8Batch cert8Atlas 320 32 = true := by decide +kernel
theorem cert8_batch_11 : cert8Batch cert8Atlas 352 32 = true := by decide +kernel
theorem cert8_batch_12 : cert8Batch cert8Atlas 384 32 = true := by decide +kernel
theorem cert8_batch_13 : cert8Batch cert8Atlas 416 32 = true := by decide +kernel
theorem cert8_batch_14 : cert8Batch cert8Atlas 448 32 = true := by decide +kernel
theorem cert8_batch_15 : cert8Batch cert8Atlas 480 32 = true := by decide +kernel
theorem cert8_batch_16 : cert8Batch cert8Atlas 512 32 = true := by decide +kernel
theorem cert8_batch_17 : cert8Batch cert8Atlas 544 32 = true := by decide +kernel
theorem cert8_batch_18 : cert8Batch cert8Atlas 576 32 = true := by decide +kernel
theorem cert8_batch_19 : cert8Batch cert8Atlas 608 32 = true := by decide +kernel
theorem cert8_batch_20 : cert8Batch cert8Atlas 640 32 = true := by decide +kernel
theorem cert8_batch_21 : cert8Batch cert8Atlas 672 32 = true := by decide +kernel
theorem cert8_batch_22 : cert8Batch cert8Atlas 704 32 = true := by decide +kernel

end Selection
