import Run18ShannonLog

/-! A Gaussian left tail at linear scale, in log coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem winning18_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => shannon18L (c*x)/x^2) atTop (𝓝 (c^2/2)) := by
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop hc
  have h := (shannon18_mass.comp ht).const_mul (c^2)
  rw [← mul_div_assoc,mul_one] at h
  refine h.congr (fun x => ?_)
  rw [Function.comp_apply,mul_pow,← mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

theorem winning18_quotient {ι : Type*} {F : Filter ι} {x d : ι → ℝ}
    (hx : Tendsto x F atTop) {v : ℝ} (hd : Tendsto d F (𝓝 v)) :
    Tendsto (fun i => (x i-d i)^2/(x i)^2) F (𝓝 1) := by
  have h := ((hd.div_atTop hx).const_sub 1).pow 2
  rw [sub_zero,one_pow] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  rw [← div_pow,sub_div,div_self hi.ne']

end Selection
