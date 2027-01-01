import Run18ScanPoint

/-! Vanishing correction on the K scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem scan18_speed :
    Tendsto (fun x : ℝ => barrier18Z x/x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => √(2/x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact div_nonneg (barrier18_z_pos x) hx
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp : 0 < x := zero_lt_one.trans_le hx
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity),div_pow,barrier18_z_sq hx]
  calc
    _ ≤ 2*x/x^2 := div_le_div_of_nonneg_right
      (by linarith only [log_le_sub_one_of_pos hp]) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem scan18_scaled :
    Tendsto (fun m : ℕ => (barrier18Main m+1)/barrier18K m)
      atTop (𝓝 (1/bin18Lambda)) := by
  have hu := scan18_speed.comp barrier18_K_limit
  have hv := (tendsto_const_nhds (x := log 2/2)).div_atTop barrier18_K_limit
  have he := ((hu.const_add (1:ℝ)).div_const bin18Lambda).sub hv
  simp only [add_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with m hm
  change (1+barrier18Z (barrier18K m)/barrier18K m)/bin18Lambda -
    log 2/2/barrier18K m = (barrier18Main m+1)/barrier18K m
  unfold barrier18Main
  have hk := barrier18_K_pos hm
  have hpos := bin18_lambda
  field_simp
  ring

end Selection
