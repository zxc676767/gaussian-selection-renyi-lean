import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_01 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 1 j = true := by decide +kernel

theorem cert8_point_kernel_02 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 2 j = true := by decide +kernel

theorem cert8_point_kernel_03 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 3 j = true := by decide +kernel

theorem cert8_point_kernel_04 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 4 j = true := by decide +kernel

theorem cert8_point_kernel_05 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 5 j = true := by decide +kernel

theorem cert8_point_kernel_06 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 6 j = true := by decide +kernel

theorem cert8_point_kernel_07 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 7 j = true := by decide +kernel

theorem cert8_point_kernel_08 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 8 j = true := by decide +kernel

theorem cert8_point_kernel_09 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 9 j = true := by decide +kernel

end Selection