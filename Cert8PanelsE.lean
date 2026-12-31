import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_37 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 37 j = true := by decide +kernel

theorem cert8_point_kernel_38 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 38 j = true := by decide +kernel

theorem cert8_point_kernel_39 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 39 j = true := by decide +kernel

theorem cert8_point_kernel_40 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 40 j = true := by decide +kernel

theorem cert8_point_kernel_41 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 41 j = true := by decide +kernel

theorem cert8_point_kernel_42 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 42 j = true := by decide +kernel

theorem cert8_point_kernel_43 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 43 j = true := by decide +kernel

theorem cert8_point_kernel_44 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 44 j = true := by decide +kernel

theorem cert8_point_kernel_45 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 45 j = true := by decide +kernel

end Selection