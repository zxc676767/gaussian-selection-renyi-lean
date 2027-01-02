import Run18BarrierTail
import MillsBarrier
import Run18BinaryChord

/-! The Gaussian tail and its density-to-mass ratio on the left. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def shannon18P (x : ℝ) := gaussianPhi (-x)
def shannon18L (x : ℝ) := -log (shannon18P x)
def shannon18W (x : ℝ) := gaussianOmega (-x)

theorem shannon18_log :
    Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) := by
  simpa only [pow_one,one_mul,add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)

theorem shannon18_ratio : Tendsto (fun x => shannon18W x/x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => millsL (-x)) atTop (𝓝 0) :=
    millsL_left_limit.comp tendsto_neg_atTop_atBot
  have he := (h.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add_const 1
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change millsL (-x)/x+1 = shannon18W x/x
  unfold millsL shannon18W
  field_simp

theorem shannon18_growth : Tendsto shannon18W atTop atTop := by
  have h := shannon18_ratio.mul_atTop (by norm_num) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_mul_cancel₀ _ hx.ne'

end Selection
