import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_19 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 19 j = true := by decide +kernel

theorem cert8_point_kernel_20 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 20 j = true := by decide +kernel

theorem cert8_point_kernel_21 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 21 j = true := by decide +kernel

theorem cert8_point_kernel_22 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 22 j = true := by decide +kernel

theorem cert8_point_kernel_23 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 23 j = true := by decide +kernel

theorem cert8_point_kernel_24 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 24 j = true := by decide +kernel

theorem cert8_point_kernel_25 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 25 j = true := by decide +kernel

theorem cert8_point_kernel_26 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 26 j = true := by decide +kernel

theorem cert8_point_kernel_27 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 27 j = true := by decide +kernel

end Selection