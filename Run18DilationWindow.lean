import Run18DilationBase
import CdfShift

/-! Integral of the excess above the unpenalized label, and the
nonnegative weight entering the supporting-line argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

def dilation18Area (m : ℕ) (x t : ℝ) :=
  gaussianPhi t * (1-(gaussianPhi (t+x))^m)

def dilation18Weight (m l : ℕ) (x t : ℝ) :=
  (dilation18Base m l (gaussianPhi (t+x)))^(l-1)

def dilation18Term (m l : ℕ) (x y t : ℝ) :=
  gaussianPhi t * gaussianPhi (-(t+y)) * dilation18Weight m l x t

theorem dilation18_weight (hm : 0 < m) (hl : m ≤ l) (x t : ℝ) :
    dilation18Weight m l x t ∈ Ioc 0 1 := by
  have hb := dilation18_base hm hl (a := gaussianPhi (t+x))
    ⟨gaussianPhi_pos _,gaussianPhi_le_one _⟩
  exact ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2⟩

theorem dilation18_mono (hm : 0 < m) (hl : m ≤ l) (x : ℝ) :
    Monotone (dilation18Weight m l x) := by
  intro t u h
  apply pow_le_pow_left₀
  · exact (dilation18_base hm hl (a := gaussianPhi (t+x))
      ⟨gaussianPhi_pos _,gaussianPhi_le_one _⟩).1.le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (gaussianPhi_mono (add_le_add_right h x)) 1) (by positivity : 0 ≤ (m:ℝ)/l)) 1

end Selection
