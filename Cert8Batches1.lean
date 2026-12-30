import Cert8Atlas

/-! Kernel reduction of the local residual certificates. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem cert8_batch_23 : cert8Batch cert8Atlas 736 32 = true := by decide +kernel
theorem cert8_batch_24 : cert8Batch cert8Atlas 768 32 = true := by decide +kernel
theorem cert8_batch_25 : cert8Batch cert8Atlas 800 32 = true := by decide +kernel
theorem cert8_batch_26 : cert8Batch cert8Atlas 832 32 = true := by decide +kernel
theorem cert8_batch_27 : cert8Batch cert8Atlas 864 32 = true := by decide +kernel
theorem cert8_batch_28 : cert8Batch cert8Atlas 896 32 = true := by decide +kernel
theorem cert8_batch_29 : cert8Batch cert8Atlas 928 32 = true := by decide +kernel
theorem cert8_batch_30 : cert8Batch cert8Atlas 960 32 = true := by decide +kernel
theorem cert8_batch_31 : cert8Batch cert8Atlas 992 32 = true := by decide +kernel
theorem cert8_batch_32 : cert8Batch cert8Atlas 1024 32 = true := by decide +kernel
theorem cert8_batch_33 : cert8Batch cert8Atlas 1056 32 = true := by decide +kernel
theorem cert8_batch_34 : cert8Batch cert8Atlas 1088 32 = true := by decide +kernel
theorem cert8_batch_35 : cert8Batch cert8Atlas 1120 32 = true := by decide +kernel
theorem cert8_batch_36 : cert8Batch cert8Atlas 1152 32 = true := by decide +kernel
theorem cert8_batch_37 : cert8Batch cert8Atlas 1184 32 = true := by decide +kernel
theorem cert8_batch_38 : cert8Batch cert8Atlas 1216 32 = true := by decide +kernel
theorem cert8_batch_39 : cert8Batch cert8Atlas 1248 32 = true := by decide +kernel
theorem cert8_batch_40 : cert8Batch cert8Atlas 1280 32 = true := by decide +kernel
theorem cert8_batch_41 : cert8Batch cert8Atlas 1312 32 = true := by decide +kernel
theorem cert8_batch_42 : cert8Batch cert8Atlas 1344 32 = true := by decide +kernel
theorem cert8_batch_43 : cert8Batch cert8Atlas 1376 32 = true := by decide +kernel
theorem cert8_batch_44 : cert8Batch cert8Atlas 1408 32 = true := by decide +kernel
theorem cert8_batch_45 : cert8Batch cert8Atlas 1440 32 = true := by decide +kernel

end Selection
