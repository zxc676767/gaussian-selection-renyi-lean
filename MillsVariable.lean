import MillsBarrier
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def millsX := Function.invFun millsL

theorem millsX_l (x : ℝ) : millsX (millsL x) = x :=
  Function.leftInverse_invFun millsL_strict.injective x

theorem millsL_x {u : ℝ} (hu : 0 < u) : millsL (millsX u) = u := by
  obtain ⟨a,ha,hb⟩ := ((eventually_lt_atBot u).and
    (millsL_left_limit.eventually (gt_mem_nhds hu))).exists
  have hcont : Continuous millsL := continuous_iff_continuousAt.mpr fun t =>
    (millsL_deriv t).continuousAt
  have h : u < millsL u := lt_add_of_pos_right _ (gaussianOmega_pos _)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ha.le hcont.continuousOn
    (show u ∈ Icc (millsL a) (millsL u) from ⟨le_of_lt hb,h.le⟩)
  rw [← hx,millsX_l]

theorem millsX_cont {u : ℝ} (hu : 0 < u) : ContinuousAt millsX u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : millsL (millsX u - ε) < u :=
    (millsL_strict (sub_lt_self (millsX u) hε)).trans_eq (millsL_x hu)
  have h2 : u < millsL (millsX u + ε) :=
    (millsL_x hu).symm.trans_lt (millsL_strict (lt_add_of_pos_right _ hε))
  refine ⟨min (u-millsL (millsX u-ε)) (millsL (millsX u+ε)-u),
    lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), ?_⟩
  intro z hz
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hz
  have h3 : millsL (millsX u-ε) < z := by linarith
  have h4 : z < millsL (millsX u+ε) := by linarith
  have hz' := (millsL_pos _).trans h3
  have h5 := millsL_strict.lt_iff_lt.mp (h3.trans_eq (millsL_x hz').symm)
  have h6 := millsL_strict.lt_iff_lt.mp ((millsL_x hz').trans_lt h4)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem millsX_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt millsX (millsV (millsX u))⁻¹ u := by
  apply HasDerivAt.of_local_left_inverse (millsX_cont hu) (millsL_deriv _) (millsV_pos _).ne'
  filter_upwards [lt_mem_nhds hu] with z hz
  exact millsL_x hz

end Selection
