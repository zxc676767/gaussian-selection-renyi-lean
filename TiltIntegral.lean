import LongWindow
import FisherWeight
import MillsShift
import TriadMomentsBase

/-! A backward difference controls the first moment by the standard density. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Selection

def tiltD (K : ℝ → ℝ) (x t : ℝ) := K t * gaussianOmega (t+x)

theorem tiltD_cont {K : ℝ → ℝ} (hc : Continuous K) (x : ℝ) :
    Continuous (tiltD K x) :=
  hc.mul ((continuous_iff_continuousAt.mpr fun u => (gaussianOmega_deriv u).continuousAt).comp
    (continuous_id.add continuous_const))

theorem tiltD_int {K : ℝ → ℝ} (hc : Continuous K)
    (hk : ∀ t, 0 < K t) (hu : ∀ t, K t ≤ gaussianPhi t)
    {x : ℝ} (hx : 0 ≤ x) : Integrable (tiltD K x) := by
  refine (integrable_gaussianPDFReal 0 1).mono' (tiltD_cont hc x).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < tiltD K x t from
    mul_pos (hk t) (gaussianOmega_pos _)),← gaussianPhi_mul_omega]
  exact mul_le_mul (hu t) (gaussianOmega_strictAnti.antitone (by linarith : t ≤ t+x))
    (gaussianOmega_pos _).le (gaussianPhi_pos _).le

theorem tiltD_moment {K : ℝ → ℝ} (hc : Continuous K)
    (hk : ∀ t, 0 < K t) (hu : ∀ t, K t ≤ gaussianPhi t)
    {x : ℝ} (hx : 1 ≤ x) :
    Integrable (fun t => tiltD K x t * millsL (t+x)) := by
  have hL : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  refine (integrable_gaussianPDFReal 0 1).mono' ((tiltD_cont hc x).mul
    (hL.comp (continuous_id.add continuous_const))).aestronglyMeasurable ?_
  filter_upwards with t
  have hl := long_omega_tangent (t+x) (t+x-1)
  rw [(gaussianOmega_deriv _).deriv] at hl
  have hb : gaussianOmega (t+x)*millsL (t+x) ≤ gaussianOmega t := by
    unfold millsL
    linarith only [hl,gaussianOmega_pos (t+x),
      gaussianOmega_strictAnti.antitone (by linarith : t ≤ t+x-1)]
  rw [Real.norm_eq_abs,tiltD,mul_assoc,abs_of_pos (mul_pos (hk t)
    (mul_pos (gaussianOmega_pos _) (millsL_pos _))),← gaussianPhi_mul_omega]
  exact mul_le_mul (hu t) hb (mul_pos (gaussianOmega_pos _) (millsL_pos _)).le
    (gaussianPhi_pos _).le

theorem tiltD_parts {K G : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt K (K t * G t) t)
    (hk : ∀ t, 0 < K t) (hu : ∀ t, K t ≤ gaussianPhi t)
    {x : ℝ} (hx : 1 ≤ x) (hg : Integrable (fun t => tiltD K x t * G t)) :
    (∫ t, tiltD K x t * millsL (t+x)) = ∫ t, tiltD K x t * G t := by
  have hh (t : ℝ) : HasDerivAt (fun z => gaussianOmega (z+x))
      (-(gaussianOmega (t+x)*millsL (t+x))) t := by
    convert (gaussianOmega_deriv (t+x)).comp t ((hasDerivAt_id' t).add_const x) using 1
    unfold millsL
    ring
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hd hh
    (by
      convert (tiltD_moment hc hk hu hx).neg using 1
      ext t
      simp only [Pi.mul_apply,Pi.neg_apply,tiltD,mul_neg,← mul_assoc])
    (by
      convert hg using 1
      ext t
      simp only [Pi.mul_apply,tiltD]
      ring)
    (tiltD_int hc hk hu (by linarith : 0 ≤ x))
  simp only [mul_neg,← mul_assoc,integral_neg,mul_right_comm (K _) (G _),neg_inj] at h
  exact h

end Selection
