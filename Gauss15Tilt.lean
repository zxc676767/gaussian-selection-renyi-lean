import Gauss15Tail
import Gauss15Norm

noncomputable section
open Set MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology
namespace Selection

theorem gauss15_horizontal (x y : ℝ) {d : ℝ} (hd : d ≤ x) :
    ‖gauss15Φ ((x:ℂ)+y*I)-gauss15Φ ((d:ℂ)+y*I)‖ ≤
      (gaussianPhi x-gaussianPhi d)*Real.exp (y^2/2) := by
  let G := fun t : ℝ => gauss15φ ((t:ℂ)+y*I)
  have h (s : ℝ) :
      HasDerivAt (fun t : ℝ => gauss15Φ ((t:ℂ)+y*I)) (G s) s := by
    have hi := (gauss15_cdf _).comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).add_const (y*I))
    simpa only [Function.comp_def,G,mul_one] using hi.comp_ofReal
  have hc : Continuous G := by unfold G gauss15φ; fun_prop
  have hb : Continuous (fun t : ℝ => gaussianPDFReal 0 1 t*Real.exp (y^2/2)) := by
    simp_rw [scoreNormal_identity]
    fun_prop
  have hh : ∀ᵐ t ∂volume.restrict (uIoc d x), ‖G t‖ ≤
      gaussianPDFReal 0 1 t*Real.exp (y^2/2) :=
    Eventually.of_forall fun t => by
      unfold G
      rw [gauss15_density_mod]
      simp
  have hg := intervalIntegral.norm_integral_le_of_norm_le hh (hb.intervalIntegrable _ _)
  have hv (t : ℝ) := (gaussianPhi_deriv t).mul_const (Real.exp (y^2/2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t) (hb.intervalIntegrable _ _),
    ←sub_mul,_root_.abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (gaussianPhi_mono hd))
      (Real.exp_pos _).le)] at hg
  exact hg

theorem gauss15_tilt (z : ℂ) :
    ‖gauss15Φ z‖ ≤ gaussianPhi z.re * Real.exp (z.im^2/2) := by
  have ht := ((tendsto_const_nhds (x := gaussianPhi z.re)).sub triad_Phi_bot).mul_const
    (Real.exp (z.im^2/2))
  have hl := ht.add (gauss15_decay z.im)
  rw [sub_zero,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_le_atBot z.re] with d hd
  have h := gauss15_horizontal z.re z.im hd
  rw [re_add_im] at h
  exact sub_le_iff_le_add.mp
    ((norm_sub_norm_le _ _).trans h)

end Selection