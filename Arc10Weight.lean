import Cap10Base
import StrongShortDensity
import TriadMomentsBase

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def arc10E (s x t : ℝ) := exp ((s-x)*t+(x^2-s^2)/2)
def arc10F (d x e b c t : ℝ) :=
  b*gaussianPhi (t-d)+c*gaussianPhi (t-e)-gaussianPhi (t-x)
def arc10G (d x e b c t : ℝ) :=
  gaussianPDFReal 0 1 (t-x)*(b*arc10E d x t+c*arc10E e x t-1)

theorem arc10_pdf (s x t : ℝ) :
    gaussianPDFReal 0 1 (t-x)*arc10E s x t = gaussianPDFReal 0 1 (t-s) := by
  rw [strong_pdf_id,strong_pdf_id,arc10E,mul_assoc,← exp_add]
  congr 2
  ring

theorem arc10_d (d x e b c t : ℝ) :
    HasDerivAt (arc10F d x e b c) (arc10G d x e b c t) t := by
  have hd (s : ℝ) : HasDerivAt (fun u => gaussianPhi (u-s)) (gaussianPDFReal 0 1 (t-s)) t := by
    simpa only [mul_one] using (gaussianPhi_deriv (t-s)).comp t ((hasDerivAt_id' t).sub_const s)
  convert (((hd d).const_mul b).add ((hd e).const_mul c)).sub (hd x) using 1
  unfold arc10G
  rw [← arc10_pdf d x t,← arc10_pdf e x t]
  ring

theorem arc10_limit (d x e b c : ℝ) : Tendsto (arc10F d x e b c) atBot (𝓝 0) := by
  have ht (s : ℝ) : Tendsto (fun t => gaussianPhi (t-s)) atBot (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -(t-s)) atBot atTop :=
      tendsto_atTop.mpr fun r => by
        filter_upwards [eventually_le_atBot (s-r)] with t ht
        linarith only [ht]
    simpa only [Function.comp_def,neg_neg] using triad_Phi_neg_limit.comp h
  simpa only [mul_zero,add_zero,sub_zero] using
    (((ht d).const_mul b).add ((ht e).const_mul c)).sub (ht x)

theorem arc10_exp (s x t u : ℝ) :
    arc10E s x t + arc10E s x t*(s-x)*(u-t) ≤ arc10E s x u := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((s-x)*(u-t)))
    (exp_pos ((s-x)*t+(x^2-s^2)/2)).le
  rw [← exp_add,show (s-x)*t+(x^2-s^2)/2+(s-x)*(u-t) = (s-x)*u+(x^2-s^2)/2 by ring] at h
  unfold arc10E
  linarith only [h]

end Selection
