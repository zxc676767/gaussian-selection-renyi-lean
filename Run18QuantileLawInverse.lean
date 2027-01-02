import Run18BinaryCrossing
import Run18BinaryChord
import MillsVariable

/-! The threshold in variance two on the negative log probability
scale. We work with the inverse of the negative log cdf. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

def quant18Y := Function.invFun normalLoss

def quant18X (k : ℝ) := -√2 * quant18Y k

def quant18H (k : ℝ) := gaussianOmega (quant18Y k)

theorem quant18_left (x : ℝ) : quant18Y (normalLoss x) = x :=
  Function.leftInverse_invFun bin18_decr.injective x

theorem quant18_right (hk : 0 < k) : normalLoss (quant18Y k) = k := by
  obtain ⟨x,hx⟩ := bin18_inverse (show exp (-k) ∈ Ioo (0:ℝ) 1 from
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hk)⟩)
  have h : normalLoss x = k := by rw [normalLoss,hx,log_exp,neg_neg]
  rw [←h,quant18_left]

theorem quant18_cdf (hk : 0 < k) : gaussianPhi (quant18Y k) = exp (-k) := by
  have h := quant18_right hk
  unfold normalLoss at h
  rw [show -k = log (gaussianPhi (quant18Y k)) by linarith only [h],
    exp_log (gaussianPhi_pos _)]

theorem quant18_cont (hk : 0 < k) : ContinuousAt quant18Y k := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  have h1 : normalLoss (quant18Y k + ε) < k :=
    (bin18_decr (lt_add_of_pos_right _ he)).trans_eq (quant18_right hk)
  have h2 : k < normalLoss (quant18Y k - ε) :=
    (quant18_right hk).symm.trans_lt (bin18_decr (sub_lt_self _ he))
  filter_upwards [lt_mem_nhds hk,Ioo_mem_nhds h1 h2] with t ht hv
  have ha := bin18_decr.lt_iff_lt.mp (hv.1.trans_eq (quant18_right ht).symm)
  have hb := bin18_decr.lt_iff_lt.mp ((quant18_right ht).trans_lt hv.2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [ha,hb]

theorem quant18_d (hk : 0 < k) : HasDerivAt quant18Y (-quant18H k)⁻¹ k := by
  apply HasDerivAt.of_local_left_inverse (quant18_cont hk) (normalLoss_deriv _)
    (neg_ne_zero.mpr (gaussianOmega_pos _).ne')
  filter_upwards [lt_mem_nhds hk] with t ht using quant18_right ht

theorem quant18_bot : Tendsto quant18Y atTop atBot := by
  apply tendsto_atBot.mpr
  intro y
  filter_upwards [eventually_gt_atTop (normalLoss y)] with t ht
  exact (bin18_decr.lt_iff_lt.mp (ht.trans_eq
    (quant18_right ((normalLoss_pos y).trans ht)).symm)).le

end Selection
