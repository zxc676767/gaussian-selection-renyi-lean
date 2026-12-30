import ThresholdLift
import ScoreDerivMean

noncomputable section
open Real Selection MeasureTheory ProbabilityTheory
namespace SharpGap

def doubleLaw : Fin 2 → ℝ := fun _ => 1/2
def doubleJ (a : ℝ) := gaussianJ doubleLaw (fun _ => a)
def doubleKernel (a y t : ℝ) := (gaussianPhi (t-a))^2 * gaussianOmega (t-y)

theorem double_prob : Law doubleLaw := by
  constructor
  · intro i; norm_num [doubleLaw]
  norm_num [doubleLaw,Finset.sum_const]

theorem double_support : positiveSupport doubleLaw = Finset.univ := by
  ext i
  rw [mem_positiveSupport]
  norm_num [doubleLaw]

theorem double_K (a t : ℝ) : gaussianK doubleLaw (fun _ => a) t = (gaussianPhi (t-a))^2 := by
  simp [gaussianK,double_support]

theorem double_eq (a y : ℝ) : doubleJ a y = ∫ t, doubleKernel a y t := by
  unfold doubleJ gaussianJ doubleKernel
  simp_rw [double_K]

theorem double_int (a y : ℝ) : Integrable (doubleKernel a y) := by
  have h := gaussianJ_kernel_integrable double_prob (fun _ => a) y
  simp_rw [double_K] at h
  exact h

theorem double_base (a : ℝ) : doubleJ a a = 1/2 := by
  have h := pairKernel_mass a a
  rw [sub_self,pairWin_zero] at h
  rw [double_eq, ← h]
  apply integral_congr_ae
  filter_upwards with t
  rw [doubleKernel, pairKernel, sq, mul_assoc, gaussianPhi_mul_omega, mul_comm]

theorem double_d (a : ℝ) : HasDerivAt (doubleJ a) (1/√π) a := by
  have hd := (gaussianJ_differentiable double_prob (fun _ => a) a).hasDerivAt
  rw [gaussianJ_deriv_sum double_prob] at hd
  convert hd using 1
  have he (t : ℝ) :
      gaussianK doubleLaw (fun _ => a) t * gaussianOmega (t-a) *
        gaussianReverseSum doubleLaw (fun _ => a) t = 2 * (gaussianPDFReal 0 1 (t-a))^2 := by
    simp only [double_K,gaussianReverseSum,double_support,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [← gaussianPhi_mul_omega]
    ring
  simp_rw [he]
  rw [integral_mul_left, integral_sub_right_eq_self (fun x => (gaussianPDFReal 0 1 x)^2),
    triad_integral_sq]
  ring

end SharpGap
