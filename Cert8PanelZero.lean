import Rates8Weights
import Cert8Witness

/-! Kernel validation of the thousandth roots at quadrature points. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem cert8_point_kernel_00 :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness 0 j = true := by decide +kernel

end Selection
