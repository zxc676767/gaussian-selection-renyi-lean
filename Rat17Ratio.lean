import Rat17Gauss

noncomputable section
open Real ProbabilityTheory
namespace Selection

theorem rat17_pdf_lower {t : ℝ} (ht : |t| ≤ 14) :
    1/10^48 ≤ gaussianPDFReal 0 1 t := by
  have hc : 1/3 ≤ scoreNormalConst := by
    have hh := (abs_le.mp rat17_constant).1
    unfold rat17Const at hh
    linarith only [hh]
  have he : (t^2)/2 ≤ (98:ℕ)*1 := by
    norm_num
    linarith only [sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2]
  have hi : exp (t^2/2) ≤ 3^98 := by
    refine (exp_le_exp.mpr he).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  rw [scoreNormal_identity,neg_div,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [hi,hc]

theorem rat17_omega {t : ℝ} (ht : |t| ≤ 14) : |gaussianOmega t| ≤ 15 := by
  rw [abs_of_pos (gaussianOmega_pos _)]
  exact (strip_omega_bound (by norm_num : (0:ℝ) ≤ 14) (abs_le.mp ht).1).trans_eq (by norm_num)

theorem rat17_cdf_lower {t : ℝ} (ht : |t| ≤ 14) :
    1/10^50 ≤ gaussianPhi t := by
  have h := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (rat17_omega ht))
    (gaussianPhi_pos t).le
  rw [gaussianPhi_mul_omega] at h
  linarith only [h,rat17_pdf_lower ht]

def rat17Ratio (t : ℝ) := rat17Pdf t / rat17Cdf t

theorem rat17_ratio {t : ℝ} (ht : |t| ≤ 14) :
    0 < rat17Cdf t ∧ |rat17Ratio t| ≤ 16 := by
  have h20 : |t| ≤ 20 := ht.trans (by norm_num)
  have hh := rat17_cdf_lower ht
  have hs := abs_le.mp (rat17_cdf h20)
  have he : 0 < rat17Cdf t := by linarith only [hh,hs]
  refine ⟨he,?_⟩
  have hl := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (rat17_omega ht))
    (gaussianPhi_pos t).le
  rw [gaussianPhi_mul_omega] at hl
  rw [rat17Ratio,abs_div,abs_of_pos he,div_le_iff₀ he,abs_le]
  have hf := abs_le.mp (rat17_pdf h20)
  constructor <;> linarith only [hh,hs,hl,hf,rat17_pdf_lower ht]

end Selection
