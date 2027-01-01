import MillsConclusion
import TriadMomentsBase
import OddsShape
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Binary entropy comparison. Strict convexity of the Gaussian
log odds follows directly from the strict Mills curvature theorem. -/
noncomputable section
open Real Set ProbabilityTheory Filter
open scoped Topology
namespace Selection

def bin18Log (x : ℝ) := log (gaussianPhi x) - log (gaussianPhi (-x))
def bin18Slope (x : ℝ) := bin18Log x/x

theorem bin18_log (x : ℝ) :
    HasDerivAt bin18Log (gaussianOmega x + gaussianOmega (-x)) x := by
  have ha := (gaussianPhi_deriv x).log (gaussianPhi_pos x).ne'
  have hb := ((gaussianPhi_deriv (-x)).comp x (hasDerivAt_id' x).neg).log
    (gaussianPhi_pos (-x)).ne'
  unfold bin18Log
  convert ha.sub hb using 1
  simp only [Function.comp_def,gaussianOmega]
  ring

theorem bin18_convex : StrictConvexOn ℝ (Ici 0) bin18Log := by
  have hm : StrictMono (deriv gaussianOmega) := strictMono_of_deriv_pos gaussianOmega_second_pos
  refine strictConvexOn_of_deriv2_pos (convex_Ici _)
    (fun x _ => (bin18_log x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  have hd : deriv bin18Log = fun u => gaussianOmega u + gaussianOmega (-u) :=
    funext fun u => (bin18_log u).deriv
  change 0 < deriv (deriv bin18Log) x
  rw [hd]
  have hf (y) := (gaussianOmega_deriv y).differentiableAt.hasDerivAt
  have hh := (hf x).add ((hf (-x)).comp x (hasDerivAt_id' x).neg)
  change HasDerivAt (fun u => gaussianOmega u + gaussianOmega (-u)) _ x at hh
  rw [hh.deriv]
  linarith only [hm (show -x < x by linarith only [hx])]

theorem bin18_slope : StrictMonoOn bin18Slope (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  have hb := div_pos hx hy
  have ha : 0 < 1-x/y := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have he := bin18_convex.2 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le)
    hy.ne ha hb (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
    div_mul_cancel₀ _ hy.ne',show bin18Log 0 = 0 by simp [bin18Log],mul_zero,zero_add] at he
  rw [bin18Slope,bin18Slope,div_lt_div_iff₀ hx hy]
  have hh := mul_lt_mul_of_pos_right he hy
  rwa [mul_right_comm (x/y) (bin18Log y),div_mul_cancel₀ _ hy.ne',mul_comm x] at hh

end Selection
