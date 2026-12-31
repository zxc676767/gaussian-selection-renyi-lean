import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_10 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 10 j = true := by decide +kernel

theorem cert8_point_kernel_11 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 11 j = true := by decide +kernel

theorem cert8_point_kernel_12 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 12 j = true := by decide +kernel

theorem cert8_point_kernel_13 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 13 j = true := by decide +kernel

theorem cert8_point_kernel_14 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 14 j = true := by decide +kernel

theorem cert8_point_kernel_15 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 15 j = true := by decide +kernel

theorem cert8_point_kernel_16 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 16 j = true := by decide +kernel

theorem cert8_point_kernel_17 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 17 j = true := by decide +kernel

theorem cert8_point_kernel_18 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 18 j = true := by decide +kernel

end Selection