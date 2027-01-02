import Run18ShannonTail

/-! Logarithmic asymptotic of the Gaussian tail at a positive argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_square : Tendsto (fun x : ℝ => x^2) atTop atTop :=
  tendsto_pow_atTop (by decide)

theorem shannon18_omega :
    Tendsto (fun x => log (shannon18W x)/x^2) atTop (𝓝 0) := by
  have h := ((shannon18_log.comp shannon18_growth).mul shannon18_ratio).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hw : 0 < shannon18W x := gaussianOmega_pos _
  change log (shannon18W x)/shannon18W x * (shannon18W x/x)/x = _
  field_simp
  exact Or.inl (pow_two x)

theorem shannon18_identity (x : ℝ) :
    shannon18L x = log (shannon18W x) - log barrier18C + x^2/2 := by
  have h := congrArg log ((gaussianPhi_mul_omega (-x)).trans (barrier18_pdf (-x)))
  have hc : 0 < barrier18C := by unfold barrier18C; positivity
  rw [Real.log_mul (gaussianPhi_pos _).ne' (gaussianOmega_pos _).ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne',log_exp,neg_sq] at h
  unfold shannon18L shannon18P shannon18W
  linarith only [h]

theorem shannon18_mass :
    Tendsto (fun x => shannon18L x / x^2) atTop (𝓝 (1/2)) := by
  have h := (shannon18_omega.sub ((tendsto_const_nhds (x := log barrier18C)).div_atTop
    shannon18_square)).add_const (1/2)
  rw [sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [shannon18_identity,add_div,sub_div,div_right_comm (x^2) 2 (x^2),div_self (pow_ne_zero 2 hx.ne')]

end Selection
