import Run18RarePivot
import Run18FloorDerivative

/-! Use the square root of the support scale as the variable. -/
noncomputable section
open Real Set
namespace Selection

def rare18Gap (x : ℝ) := rare18A*(x+rare18A)-floor18A (rare18D+x^2)
def rare18Slope (x : ℝ) := rare18A-x*exp (-(rare18D+x^2)/2)

theorem rare18_origin : 0 < rare18Gap 0 := by
  have hp := rare18_d.1
  have hh := add_one_le_exp (-rare18D/2)
  rw [rare18Gap,zero_add,←sq,←rare18D,zero_pow (by decide),add_zero,floor18A]
  linarith only [hp,hh]

theorem rare18_stationary : rare18Gap rare18S = 0 ∧ rare18Slope rare18S = 0 := by
  rw [rare18Gap,rare18Slope,rare18_s.2,rare18_contact.1,rare18_contact.2,
    sub_self,sub_eq_zero]
  exact ⟨rfl,rfl⟩

theorem rare18_gap_d (x : ℝ) : HasDerivAt rare18Gap (rare18Slope x) x := by
  convert (((hasDerivAt_id' x).add_const rare18A).const_mul rare18A).sub
    ((floor18_a_d (rare18D+x^2)).comp x (((hasDerivAt_id' x).pow 2).const_add rare18D)) using 1
  unfold rare18Slope
  ring

theorem rare18_slope_d (x : ℝ) :
    HasDerivAt rare18Slope ((x^2-1)*exp (-(rare18D+x^2)/2)) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_add rare18D).neg.div_const 2).exp
  convert ((hasDerivAt_id' x).mul h).const_sub rare18A using 1
  ring

theorem rare18_slope_left : StrictAntiOn rare18Slope (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun t _ => (rare18_slope_d t).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(rare18_slope_d t).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide))) (exp_pos _)

theorem rare18_slope_right : StrictMonoOn rare18Slope (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun t _ => (rare18_slope_d t).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici,mem_Ioi] at ht
  rw [(rare18_slope_d t).deriv]
  exact mul_pos (sub_pos.mpr (one_lt_pow₀ ht (by decide))) (exp_pos _)

end Selection
