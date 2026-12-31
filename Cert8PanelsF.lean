import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_46 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 46 j = true := by decide +kernel

theorem cert8_point_kernel_47 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 47 j = true := by decide +kernel

theorem cert8_point_kernel_48 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 48 j = true := by decide +kernel

theorem cert8_point_kernel_49 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 49 j = true := by decide +kernel

theorem cert8_point_kernel_50 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 50 j = true := by decide +kernel

theorem cert8_point_kernel_51 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 51 j = true := by decide +kernel

theorem cert8_point_kernel_52 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 52 j = true := by decide +kernel

theorem cert8_point_kernel_53 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 53 j = true := by decide +kernel

theorem cert8_point_kernel_54 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 54 j = true := by decide +kernel

end Selection