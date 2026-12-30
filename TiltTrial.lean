import LongWindow
import MillsShift

noncomputable section
open Real Set Filter
namespace Selection

def tiltStep (v s : ℝ) := gaussianOmega (v+s/millsL v)/gaussianOmega v
def tiltSpeed (v s : ℝ) := millsL (v+s/millsL v) / millsL v * tiltStep v s
def tiltSample (v r : ℝ) := 2*tiltStep v (-r)+2*tiltStep v (2*r)
def tiltSlope (v r : ℝ) := 2*tiltSpeed v (-r)-4*tiltSpeed v (2*r)

theorem tilt_step_tangent (v s t : ℝ) :
    tiltStep v s - tiltSpeed v s * (t-s) ≤ tiltStep v t := by
  have h := long_omega_tangent (v+s/millsL v) (v+t/millsL v)
  rw [(gaussianOmega_deriv _).deriv,
    show v+t/millsL v-(v+s/millsL v)=(t-s)/millsL v by ring] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (gaussianOmega_pos v).le)
  unfold tiltSpeed tiltStep millsL
  exact le_of_eq (by ring)

theorem tilt_sample_tangent (v r s : ℝ) :
    tiltSample v s + tiltSlope v s * (r-s) ≤ tiltSample v r := by
  unfold tiltSample tiltSlope
  linarith only [tilt_step_tangent v (-s) (-r),tilt_step_tangent v (2*s) (2*r)]

theorem tilt_sample_lower {s r : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (v : ℝ) :
    min (2*tiltStep v (-1)) (tiltSample v s - |tiltSlope v s|) ≤ tiltSample v r := by
  rcases le_total 1 r with h|h
  · have ht : tiltStep v (-1) ≤ tiltStep v (-r) := by
      apply div_le_div_of_nonneg_right _ (gaussianOmega_pos v).le
      apply gaussianOmega_strictAnti.antitone
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (neg_le_neg h) (millsL_pos _).le)
    have hu : 0 < tiltStep v (2*r) := div_pos (gaussianOmega_pos _) (gaussianOmega_pos _)
    apply (min_le_left _ _).trans
    unfold tiltSample
    linarith
  apply (min_le_right _ _).trans
  apply le_trans _ (tilt_sample_tangent v r s)
  have habs := mul_le_of_le_one_right (abs_nonneg (tiltSlope v s))
    (show |r-s| ≤ 1 from abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  rw [← abs_mul] at habs
  linarith only [(abs_le.mp habs).1]

theorem tilt_cube : exp (log 2/3) = 2 ^ (1/3:ℝ) ∧
    2 * exp (-(2*(log 2/3))) = exp (log 2/3) ∧
    3 * exp (log 2/3) ≤ 2 * exp 1 := by
  have h₂ : 2 * exp (-(2*(log 2/3))) = exp (log 2/3) := by
    calc
      _ = exp (log 2) * exp (-(2*(log 2/3))) := by rw [exp_log (by norm_num)]
      _ = _ := by rw [← exp_add];congr 1;ring
  refine ⟨by rw [Real.rpow_def_of_pos (by norm_num)];congr 1;ring,h₂,?_⟩
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1-log 2/3)) (exp_pos (log 2/3)).le
  rw [← exp_add,sub_add_cancel] at h
  linarith only [h,mul_le_mul_of_nonneg_right (show log 2 ≤ 1.5 by linarith [log_two_lt_d9]) (exp_pos (log 2/3)).le]

end Selection
