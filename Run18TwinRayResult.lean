import Run18TwinRaySymmetry
import Orbit11Value

/-! A single real analytic reward curve covers both orders of the blocks, including their merger. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y z a b : ℝ}


def twinray18W (k m : ℕ) (d : ℝ) :=
  k * upper17Moment k 0 m 1 (1/2) d 0 + m * upper17Moment k 0 m 1 (1/2) d (-d)

theorem twinray18_reflect (k m : ℕ) (d : ℝ) :
    twinray18W k m d = twinray18W m k (-d) := by
  have he := twinray18_swap m k 1 (-d)
  rw [neg_neg] at he
  simp only [twinray18W,twinray18_swap k m 1 d,he,neg_neg]
  ring

theorem twinray18_result (hk : 0 < k) (hm : 0 < m) (d : ℝ) :
    AnalyticAt ℝ (twinray18W k m) d := by
  have hR : AnalyticAt ℝ (fun t : ℝ => ((1/2:ℝ),t)) d := analyticAt_const.prod analyticAt_id
  have hA := (upper17_analyticA hk 0 m 1 (1/2,d)).comp (f:=fun t => ((1/2:ℝ),t)) (x:=d) hR
  have hC := (upper17_analyticC hm k 0 1 (1/2,d)).comp (f:=fun t => ((1/2:ℝ),t)) (x:=d) hR
  exact ((analyticAt_const (v:=(k:ℝ))).mul hA).add ((analyticAt_const (v:=(m:ℝ))).mul hC)

theorem twinray18_value (hk : 0 < k) (hm : 0 < m) (hd : 0 < d) :
    twinray18W k m d = orbit11Value k 0 m (1/2) d := by
  rw [orbit11_value (show Orbit11Shape k 0 m (1/2) from ⟨hk,hm,by norm_num,by norm_num⟩) hd]
  simp [twinray18W,orbit11Weight,upper17Moment]

end Selection
