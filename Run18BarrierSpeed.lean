import Run18BarrierLog

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

def barrier18Rate (k : ℝ) := exp (-(bin18Lambda/8)*k)
def barrier18D (k : ℝ) := barrier18L k * (1-barrier18Rate k)

theorem barrier18_rate_speed :
    Tendsto (fun k => k*barrier18Rate k) atTop (𝓝 0) := by
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (bin18Lambda/8)
    (div_pos bin18_lambda (by norm_num))
  simpa only [Real.rpow_one,barrier18Rate] using hh

theorem barrier18_D_limit : Tendsto barrier18D atTop (𝓝 bin18Lambda) := by
  have hh := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α := ℝ)).const_mul_atTop (div_pos bin18_lambda (by norm_num : (0:ℝ) < 8)))
  have hr : Tendsto barrier18Rate atTop (𝓝 0) := by
    unfold barrier18Rate
    simpa only [Function.comp_def,id_eq,neg_mul] using hh
  simpa only [sub_zero,mul_one,barrier18D] using
    barrier18_L_limit.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hr)

theorem barrier18_D_speed :
    Tendsto (fun k => k*(bin18Lambda-barrier18D k)) atTop (𝓝 0) := by
  have hh := barrier18_L_speed.add (barrier18_L_limit.mul barrier18_rate_speed)
  rw [mul_zero,add_zero] at hh
  apply hh.congr
  intro k
  dsimp only [barrier18D]
  ring

def barrier18E (k : ℝ) := 2*k*(bin18Lambda-barrier18D k)/(bin18Lambda*barrier18D k)

theorem barrier18_E_limit : Tendsto barrier18E atTop (𝓝 0) := by
  have hh := (barrier18_D_speed.const_mul 2).div
    (barrier18_D_limit.const_mul bin18Lambda) (mul_pos bin18_lambda bin18_lambda).ne'
  simpa only [mul_zero,zero_div,←mul_assoc] using hh

end Selection
