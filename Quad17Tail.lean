import Quad17Integrand
import Clip10IBP
import TriadMoments

noncomputable section
open Set MeasureTheory ProbabilityTheory Real
namespace Selection

theorem quad17_pdf :
    gaussianPDFReal 0 1 14 ≤ 1/10^40 := by
  have hn : scoreNormalConst ≤ 1 := by
    have hh : 1 ≤ Real.sqrt (2*Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [Real.pi_gt_three]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh |>.trans (by norm_num)
  rw [scoreNormal_identity,show -((14:ℝ)^2)/2 = -((98:ℕ)*1:ℝ) by norm_num,
    exp_neg,exp_nat_mul]
  refine (mul_le_of_le_one_left (by positivity) hn).trans ?_
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (10:ℝ)^40 ≤ 2.7^98)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 98))

theorem quad17_first :
    (∫ t in Ioi (14:ℝ), gaussianPDFReal 0 1 t * t) = gaussianPDFReal 0 1 14 := by
  have hd (t : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 t*t)) t := by
    convert standardPDF_deriv t using 1
    ring
  have hh := clip10_ibp (a := 14) hd (integrable_gaussianPDFReal 0 1)
    (d17_integrable Pg9.arg).neg
  rw [integral_neg,neg_inj] at hh
  exact hh

theorem quad17_left :
    (∫ t in Iic (-(14:ℝ)), gaussianPDFReal 0 1 t) ≤ gaussianPDFReal 0 1 14 := by
  rw [←integral_comp_neg_Ioi,←quad17_first]
  simp only [triad_pdf_even]
  refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (d17_integrable Pg9.arg).integrableOn measurableSet_Ioi ?_
  intro t ht
  exact le_mul_of_one_le_right (gaussianPDFReal_nonneg _ _ _)
    ((by norm_num : (1:ℝ) ≤ 14).trans (le_of_lt ht))

theorem quad17_tails {f : ℝ → ℝ} (hi : Integrable f)
    (hn : ∀ t, 0 ≤ f t) (hu : ∀ t, f t ≤ d17Weight t) :
    |(∫ t, f t) - (∫ t in (-(14:ℝ))..(14:ℝ), f t)| ≤ 3/10^40 := by
  have hl : (∫ t in Iic (-(14:ℝ)), f t) ≤ 1/10^40 := by
    refine le_trans ?_ (quad17_left.trans quad17_pdf)
    apply setIntegral_mono_on hi.integrableOn (integrable_gaussianPDFReal 0 1).integrableOn
      measurableSet_Iic
    intro t ht
    refine (hu t).trans (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) ?_)
    simpa using strip_mills_bound (b := 0) le_rfl
      ((show t ≤ -14 from ht).trans (by norm_num))
  have hr : (∫ t in Ioi (14:ℝ), f t) ≤ 2*(1/10^40) := by
    have hs : (∫ t in Ioi (14:ℝ), 2*(gaussianPDFReal 0 1 t*t)) ≤ 2*(1/10^40) := by
      rw [integral_mul_left,quad17_first]
      exact mul_le_mul_of_nonneg_left quad17_pdf (by norm_num)
    refine le_trans ?_ hs
    apply setIntegral_mono_on hi.integrableOn ((d17_integrable Pg9.arg).const_mul
      (2:ℝ)).integrableOn measurableSet_Ioi
    intro t ht
    have ht' : 14 < t := ht
    have hg : millsL t ≤ 2*t := by
      linarith only [strip_mills_bound (by linarith : 0 ≤ t) le_rfl,ht']
    refine (hu t).trans ?_
    unfold d17Weight
    linarith only [mul_le_mul_of_nonneg_left hg (gaussianPDFReal_nonneg 0 1 t)]
  have hj : (∫ t in Iic (14:ℝ), f t) + (∫ t in Ioi (14:ℝ), f t) = ∫ t, f t := by
    rw [←compl_Iic,integral_add_compl measurableSet_Iic hi]
  have hl' : 0 ≤ ∫ t in Iic (-(14:ℝ)), f t := integral_nonneg hn
  have hr' : 0 ≤ ∫ t in Ioi (14:ℝ), f t := integral_nonneg hn
  rw [←intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,abs_le]
  constructor <;> linarith only [hl,hr,hj,hl',hr']

end Selection
