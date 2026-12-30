import LongWindow
import MillsShift

/-! The shift is measured in units of the reciprocal log slope.
The tangent inequality for that reciprocal controls both shift signs. -/
noncomputable section
open Real Set
namespace Selection

theorem tilt_reciprocal_deriv (x : ℝ) :
    HasDerivAt (fun y => (millsL y)⁻¹) (-millsV x / (millsL x)^2) x :=
  (millsL_deriv x).inv (millsL_pos x).ne'

theorem tilt_reciprocal_convex :
    StrictConvexOn ℝ univ (fun y => (millsL y)⁻¹) := by
  apply strictConvexOn_of_deriv2_pos convex_univ
    (fun x _ => (tilt_reciprocal_deriv x).continuousAt.continuousWithinAt)
  intro x _
  change 0 < deriv (deriv (fun y => (millsL y)⁻¹)) x
  rw [show deriv (fun y => (millsL y)⁻¹) = fun y => -millsV y / (millsL y)^2
    from funext fun y => (tilt_reciprocal_deriv y).deriv]
  have hd := (millsV_deriv x).neg.div ((millsL_deriv x).pow 2)
    (pow_ne_zero 2 (millsL_pos x).ne')
  rw [hd.deriv]
  convert div_pos (millsE_pos x) (pow_pos (millsL_pos x) 3) using 1
  unfold millsE barrierE millsQ
  rw [show 1 - millsV x = millsL x * gaussianOmega x by rw [millsV,sub_sub_cancel]]
  field_simp [(millsL_pos x).ne']
  ring

theorem tilt_reciprocal_tangent (v u : ℝ) :
    -millsV v / (millsL v)^2 * (u-v) ≤ (millsL u)⁻¹ - (millsL v)⁻¹ := by
  rcases lt_trichotomy v u with h|h|h
  · have ht := tilt_reciprocal_convex.convexOn.le_slope_of_hasDerivAt
      (mem_univ v) (mem_univ u) h (tilt_reciprocal_deriv v)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at ht
    exact ht
  · subst u
    simp
  have ht := tilt_reciprocal_convex.convexOn.slope_le_of_hasDerivAt
    (mem_univ u) (mem_univ v) h (tilt_reciprocal_deriv v)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
  linarith

theorem tilt_ratio_mono (s : ℝ) :
    Monotone (fun v => gaussianOmega (v+s/millsL v) / gaussianOmega v) := by
  let u := fun v => v+s/millsL v
  have hu (v : ℝ) : HasDerivAt u (1+s*(-millsV v / (millsL v)^2)) v := by
    unfold u
    simp only [div_eq_mul_inv s]
    exact (hasDerivAt_id' v).add ((tilt_reciprocal_deriv v).const_mul s)
  have hd (v : ℝ) := ((gaussianOmega_log_deriv (u v)).comp v
    (hu v)).sub (gaussianOmega_log_deriv v)
  have hm : Monotone (fun v => log (gaussianOmega (u v)) - log (gaussianOmega v)) := by
    apply monotone_of_deriv_nonneg (fun v => (hd v).differentiableAt)
    intro v
    have h := mul_nonneg (mul_pos (millsL_pos v) (millsL_pos (u v))).le
      (sub_nonneg.mpr (tilt_reciprocal_tangent v (u v)))
    change 0 ≤ deriv (fun t => ((fun z => log (gaussianOmega z)) ∘ u) t -
      log (gaussianOmega t)) v
    rw [(hd v).deriv]
    convert h using 1
    rw [show u v - v = s/millsL v by unfold u;ring]
    field_simp [(millsL_pos v).ne',(millsL_pos (u v)).ne']
    ring
  intro v w hvw
  change gaussianOmega (u v) / gaussianOmega v ≤ gaussianOmega (u w) / gaussianOmega w
  rw [← log_le_log_iff (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _))
    (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _)),
    log_div (gaussianOmega_pos _).ne' (gaussianOmega_pos _).ne',
    log_div (gaussianOmega_pos _).ne' (gaussianOmega_pos _).ne']
  exact hm hvw

end Selection

