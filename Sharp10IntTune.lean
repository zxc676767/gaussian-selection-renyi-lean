import Sharp10Integer
import Sharp10Tune
import Sharp10Constants

/-! Enclose the tuned slope using only two evaluations of the third
sampled moment, one at zero and one a rational step away. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Di :=
  cert8BoxMul (cert8BoxSub (sharp10Ci (cert8BoxRat 1 (10^24))) (sharp10Ci 0))
    (cert8BoxConst (10^24))

def sharp10Ki :=
  cert8BoxSub (cert8BoxMul (cert8BoxMul (cert8BoxConst 3)
    (cert8BoxSub (cert8BoxMul (cert8BoxConst 2) sharp10Gi) (cert8BoxConst 1))) sharp10C0i)
    (cert8BoxMul sharp10Di sharp10IBi)

theorem sharp10_Di : Cert8In sharp10Di sharp10Dq := by
  have hc : Cert8In (cert8BoxConst (10^24)) ((10:ℝ)^24) := by
    rw [show (10:ℝ)^24 = ((10^24:ℤ):ℝ) by norm_num]
    exact cert8_box_const _
  have he : sharp10Dq = (sharp10Cq (1/10^24)-sharp10Cq 0)*10^24 := by
    unfold sharp10Dq sharp10Step
    ring
  rw [he]
  exact (((sharp10_integer (sharp10_eps 24)).2.2).sub
    (sharp10_integer cert8_box_zero).2.2).mul hc

theorem sharp10_Ki : Cert8In sharp10Ki sharp10Kq := by
  have he : sharp10Kq = 3*(2*sharp10g-1)*(9/(4*π*√3))-sharp10Dq*(4*√π/3) := by
    unfold sharp10Kq sharp9Tune
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  exact ((sharp10_three.mul ((sharp10_two.mul sharp10_gi).sub sharp10_one)).mul
    sharp10_C0i).sub (sharp10_Di.mul sharp10_IBi)

end Selection
