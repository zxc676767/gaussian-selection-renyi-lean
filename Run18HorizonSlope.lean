import Run18HorizonInput

/-! Two elementary first-order limits at a vanishing positive argument. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_pos (hf : Tendsto f F (𝓝[>] 0)) :
    Tendsto (fun i => (exp (f i)-1)/f i) F (𝓝 1) := by
  have h : Tendsto (fun x => (exp x-1)/x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,exp_zero,smul_eq_mul,inv_mul_eq_div] using
      (hasDerivAt_exp 0).tendsto_slope_zero_right
  exact h.comp hf

theorem horizon18_neg (hf : Tendsto f F (𝓝[>] 0)) :
    Tendsto (fun i => (1-exp (-f i))/f i) F (𝓝 1) := by
  have hh := tendsto_nhdsWithin_iff.mp hf |>.1
  have he : Tendsto (fun i => exp (f i)) F (𝓝 (exp 0)) := Real.continuous_exp.tendsto 0 |>.comp hh
  have hl := (horizon18_pos hf).div he (exp_pos _).ne'
  rw [exp_zero,div_one] at hl
  apply hl.congr'
  filter_upwards [tendsto_nhdsWithin_iff.mp hf |>.2] with i _hi
  change (exp (f i)-1)/f i/exp (f i) = (1-exp (-f i))/f i
  rw [exp_neg,div_right_comm,sub_div,div_self (exp_pos _).ne',one_div]

end Selection
