import Run18ScoreOddsTilt

/-! The binary probability has a log tangent with the exact Gaussian hazard. Keep this slope until the last limit. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def scoremean18S (x : ℝ) := gaussianOmega (-x/√2)/√2

theorem scoremean18_shift (x : ℝ) (hu : 0 < u) :
    (∫ t, lowband18Tilt x u 0 t) ≤ scoreodds18B x * exp (u^2/2 + u*scoremean18S x) := by
  have ht := lowband18_log (div_lt_div_of_pos_right
    (show -x < u-x by linarith only [hu]) (by positivity : 0 < √(2:ℝ)))
  have he : gaussianPhi ((u-x)/√2) ≤ scoreodds18B x * exp (u*scoremean18S x) := by
    apply (log_le_log_iff (gaussianPhi_pos _) (mul_pos (scoreodds18_pos _) (exp_pos _))).mp
    rw [Real.log_mul (scoreodds18_pos _).ne' (exp_pos _).ne',log_exp]
    unfold scoreodds18B scoremean18S
    rw [show gaussianOmega (-x/√2)*((u-x)/√2 - -x/√2) =
      u*(gaussianOmega (-x/√2)/√2) by ring] at ht
    linarith only [ht]
  rw [(lowband18_tilt_mass x u 0).2,mul_zero,sub_zero,exp_add,
    ← mul_assoc (scoreodds18B x),mul_comm (scoreodds18B x),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem scoremean18_limit (y : ℝ) :
    Tendsto (fun u : ℝ => (exp (u^2/2 + u*y)-1)/u) (𝓝[>] 0) (𝓝 y) := by
  have ht : HasDerivAt (fun u : ℝ => u^2/2 + u*y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2).add
      ((hasDerivAt_id' (0:ℝ)).mul_const y)
  simpa only [zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul,
    exp_zero,one_mul,smul_eq_mul,inv_mul_eq_div] using ht.exp.tendsto_slope_zero_right

end Selection
