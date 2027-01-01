import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace Selection

theorem gauss15_under {F D : ℂ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hD : Continuous (Function.uncurry D))
    (hd : ∀ z t, HasDerivAt (fun w => F w t) (D z t) z) (z : ℂ) :
    HasDerivAt (fun w => ∫ t in (0:ℝ)..1, F w t) (∫ t in (0:ℝ)..1, D z t) z := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hc (w : ℂ) : Continuous (F w) := hF.comp (continuous_const.prod_mk continuous_id)
  have hc' (w : ℂ) : Continuous (D w) := hD.comp (continuous_const.prod_mk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hD.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
    ((hc z).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hc' z).aestronglyMeasurable ?_ (integrable_const _)
    (Eventually.of_forall fun t w _ => hd w t)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact fun w hw => hC (w,t) ⟨ball_subset_closedBall hw,Ioc_subset_Icc_self ht⟩

def gauss15Primitive (f : ℂ → ℂ) (z : ℂ) :=
  ∫ t in (0:ℝ)..1, z*f (z*t)

theorem gauss15_primitive {f g : ℂ → ℂ} (hd : ∀ z, HasDerivAt f (g z) z)
    (hg : Continuous g) (z : ℂ) : HasDerivAt (gauss15Primitive f) (f z) z := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun w => (hd w).continuousAt
  let F := fun (w : ℂ) (t : ℝ) => w*f (w*t)
  let D := fun (w : ℂ) (t : ℝ) => f (w*t)+w*(g (w*t)*t)
  have hF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hD : Continuous (Function.uncurry D) := by unfold D Function.uncurry; fun_prop
  have h (w : ℂ) (t : ℝ) : HasDerivAt (fun v => F v t) (D w t) w := by
    have h' := (hd (w*t)).comp w ((hasDerivAt_id' w).mul_const (t:ℂ))
    simpa only [F,D,Function.comp_def,one_mul] using (hasDerivAt_id' w).mul h'
  have e : (∫ t in (0:ℝ)..1, D z t) = f z := by
    have he (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)*f (z*u)) (D z t) t := by
      have h' := (hd (z*t)).comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).const_mul z)
      have h'' := (Complex.ofRealCLM.hasDerivAt (x := t)).mul h'.comp_ofReal
      convert h'' using 1
      unfold D
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((show Continuous (D z) from hD.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _)]
    simp
  rw [←e]
  exact gauss15_under hF hD h z

end Selection
