import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_28 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 28 j = true := by decide +kernel

theorem cert8_point_kernel_29 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 29 j = true := by decide +kernel

theorem cert8_point_kernel_30 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 30 j = true := by decide +kernel

theorem cert8_point_kernel_31 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 31 j = true := by decide +kernel

theorem cert8_point_kernel_32 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 32 j = true := by decide +kernel

theorem cert8_point_kernel_33 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 33 j = true := by decide +kernel

theorem cert8_point_kernel_34 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 34 j = true := by decide +kernel

theorem cert8_point_kernel_35 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 35 j = true := by decide +kernel

theorem cert8_point_kernel_36 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 36 j = true := by decide +kernel

end Selection