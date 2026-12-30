import Clip10IBP
import Cap10Bound
import StrongShortDensity
import StripSupport

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def quad10Major (t : ℝ) := (2*10^8)*(gaussianPDFReal 0 1 t*|t|^3)

theorem quad10_pdf : gaussianPDFReal 0 1 12 ≤ 1/10^31 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith only [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 72
  rw [← exp_nat_mul] at h
  have he : (10:ℝ)^31 ≤ exp 72 :=
    le_trans (by norm_num : (10:ℝ)^31 ≤ 2.71^72) (by simpa using h)
  rw [strong_pdf_id,show -(12:ℝ)^2/2 = -72 by norm_num,exp_neg,← div_eq_mul_inv]
  have hw := strip_omega_bound (x := 0) le_rfl (by norm_num)
  exact (div_le_div_of_nonneg_right (by linarith only [hw] : gaussianOmega 0/2 ≤ 1) (exp_pos _).le).trans
    (one_div_le_one_div_of_le (by norm_num) he)

theorem quad10_aux (a : ℝ) :
    (∫ t in Ioi a, gaussianPDFReal 0 1 t*t^3) = gaussianPDFReal 0 1 a*(a^2+2) := by
  let f := fun t => gaussianPDFReal 0 1 t*(t^2+2)
  let g := fun t => -(gaussianPDFReal 0 1 t*t^3)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert (standardPDF_deriv t).mul (((hasDerivAt_id' t).pow 2).add_const 2) using 1
    unfold g
    norm_num
    ring
  have hi : Integrable f := by
    unfold f
    rw [← clip10_base]
    exact cap10_int cap10_normal.offset cap10_normal.mono cap10_normal.nn cap10_normal.bdd
      ((Pg9.arg.pow 2).add (Pg9.cn 2))
  have hg : Integrable g := by
    have hh : Integrable (fun t => gaussianPDFReal 0 1 t*t^3) := by simpa using clip10_raw_int 0 3
    exact hh.neg
  have he := clip10_ibp (a := a) hd hi hg
  unfold g at he
  rw [integral_neg,neg_inj] at he
  exact he

theorem quad10_tail :
    (∫ t in Ioi (12:ℝ), quad10Major t) ≤ 1/10^19 := by
  unfold quad10Major
  rw [integral_mul_left]
  have he : (∫ t in Ioi (12:ℝ), gaussianPDFReal 0 1 t*|t|^3) =
      ∫ t in Ioi (12:ℝ), gaussianPDFReal 0 1 t*t^3 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (lt_trans (by norm_num : (0:ℝ)<12) ht)]
  rw [he,quad10_aux]
  linarith only [quad10_pdf]

theorem quad10_left :
    (∫ t in Iic (-12:ℝ), quad10Major t) ≤ 1/10^19 := by
  rw [← integral_comp_neg_Ioi 12 quad10Major]
  simpa only [quad10Major,abs_neg,triad_pdf_even] using quad10_tail

end Selection
