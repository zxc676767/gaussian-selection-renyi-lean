import Run18HorizonInput

/-! Scalar cost in the limiting comparison. The totalized real
logarithm assigns zero cost to a zero coordinate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

def shiftpair18F (x : ℝ) := x*((log x-1)^2+1)

theorem shiftpair18_zero : shiftpair18F 0 = 0 := by simp [shiftpair18F]

theorem shiftpair18_deriv (hx : 0 < x) : HasDerivAt shiftpair18F ((log x)^2) x := by
  have h := (hasDerivAt_id' x).mul
    ((((hasDerivAt_log hx.ne').sub_const 1).pow 2).add_const 1)
  convert h using 1
  field_simp
  ring

theorem shiftpair18_right : Tendsto shiftpair18F (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have h1 := horizon18_log hb
  have hh : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
  have h2 := hh.comp tendsto_inv_nhdsGT_zero
  have h0 := (tendsto_nhdsWithin_iff.mp hb).1
  have hr := (h2.add (h1.const_mul 2)).add (h0.const_mul 2)
  simp only [mul_zero,zero_add] at hr
  apply hr.congr'
  filter_upwards with x
  change (log (x⁻¹))^2 / x⁻¹+2*(x*log (1/x))+2*x = shiftpair18F x
  rw [shiftpair18F,one_div,log_inv,div_inv_eq_mul]
  ring

end Selection
