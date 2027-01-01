import Run18ValueDecay

/-! A second-order limit and the fixed-level expansion with the original
scale of the paper. The dimension is m+1. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {a h : ℝ}

theorem value18_second (ha : 1 < a) (hh : 0 < h) :
    Tendsto (fun m => barrier18K m * value18Delta a h m / log (barrier18K m)) atTop
      (𝓝 (-(1-value18R a h))) := by
  have hi := (tendsto_log_atTop.comp barrier18_K_limit).inv_tendsto_atTop
  have hs : Tendsto (fun m => value18Bound a h m / log (barrier18K m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (value18_bound_limit (h := h) ha).mul hi
  have h0 : Tendsto (fun _ : ℕ => -(1-value18R a h)) atTop (𝓝 (-(1-value18R a h))) :=
    tendsto_const_nhds
  have hl := h0.sub hs
  have hu := h0.add hs
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [value18_eventual ha hh,
      barrier18_K_limit.eventually (eventually_gt_atTop 1)] with m hm hk
    have hv := log_pos hk
    try dsimp only
    rw [le_div_iff₀ hv,sub_mul,div_mul_cancel₀ _ hv.ne']
    linarith only [(abs_le.mp hm).1]
  filter_upwards [value18_eventual ha hh,
    barrier18_K_limit.eventually (eventually_gt_atTop 1)] with m hm hk
  have hv := log_pos hk
  try dsimp only
  rw [div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne']
  linarith only [(abs_le.mp hm).2]

theorem value18_limit (ha : 1 < a) (hh : 0 < h) :
    Tendsto (fun m : ℕ => orbit11Answer true (m+1) a h -
      ((1-value18R a h)*barrier18K (m+1)+bin18G (value18R a h))) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℝ => log k/k) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hh' := (value18_second ha hh).mul (hs.comp barrier18_K_limit)
  rw [mul_zero] at hh'
  apply hh'.congr'
  filter_upwards [barrier18_K_limit.eventually (eventually_gt_atTop 1)] with m hm
  have hk := (zero_lt_one.trans hm).ne'
  have hl := (log_pos hm).ne'
  dsimp only [Function.comp_def,value18Delta,value18First]
  field_simp

end Selection
