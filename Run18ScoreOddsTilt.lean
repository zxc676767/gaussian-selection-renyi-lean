import Run18ScoreOddsMills
import CdfShift

/-! The tilted majorant has an exact integral bounded by a single exponential times the binary probability. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def scoreodds18B (x : ℝ) := gaussianPhi (-x/√2)

theorem scoreodds18_pos (x : ℝ) : 0 < scoreodds18B x := gaussianPhi_pos _

theorem scoreodds18_tilt (x t : ℝ) :
    cross (-x) t * exp (2-2*t) = lowband18Tilt x (-2) 1 t := by
  rw [← lowband18_tilt,show (-2:ℝ)*(t-1) = 2-2*t by ring]

theorem scoreodds18_mass (x : ℝ) :
    (∫ t, lowband18Tilt x (-2) 1 t) ≤ exp (4-x)*scoreodds18B x := by
  have hs := gaussianPhi_shift (-x/√2) (2/√2) (by positivity)
  have he : 2/√2 * (-x/√2) = -x := by
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num)]
    ring
  rw [he,show -x/√2 - 2/√2 = (-2-x)/√2 by ring] at hs
  rw [(lowband18_tilt_mass x (-2) 1).2,
    show (-2:ℝ)^2/2- -2*1 = 4 by norm_num,sub_eq_add_neg (4:ℝ),exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (exp_pos _).le

end Selection
