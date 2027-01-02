import Run18CenterLawScale

/-! Control the square of the logarithmic displacement of the center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

theorem centererr18_log (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => b i * log (1/b i)^2) F (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
  apply (hh.comp (tendsto_inv_nhdsGT_zero.comp hb)).congr'
  filter_upwards with i
  change (log ((b i)⁻¹))^2 / (b i)⁻¹ = _
  rw [one_div,div_inv_eq_mul,mul_comm]

theorem centererr18_small (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (centerlaw18Q (b i))^2 / b i) F (𝓝 0) := by
  let a := 4*π*horizon18Z
  have ha : 0 < a := mul_pos (by positivity) centerlaw18_z
  let t := log a - 1
  have ht := (((centererr18_log hb).add ((horizon18_log hb).const_mul (2*t))).add
    ((tendsto_nhdsWithin_iff.mp hb).1.const_mul (t^2))).div_const ((2*horizon18Z-1)^2)
  simp only [mul_zero,zero_add,zero_div] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
  have hu : 0 < b i := hi
  have hd : 0 < 2*horizon18Z-1 := by linarith only [horizon18_root.1]
  unfold centerlaw18Q
  rw [Real.log_div ha.ne' hu.ne',one_div,log_inv]
  unfold t a
  field_simp
  ring

end Selection
