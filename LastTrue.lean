import LastMean
import LastRatio
import TailLastLine

/-! The terminal moment inequality is entirely analytic and includes
both endpoints of the closed interval. -/
noncomputable section
open Set
namespace Selection

theorem zone_exit_positive {G : ℝ → ℝ} (hk : MomentZoneKernel G) (hg : Monotone G)
    {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    0 < zoneExit G y 3.5 := by
  have h1 : 1/2 ≤ 3.5-y := by linarith [hy.2]
  have h2 : 3.5-y ≤ 6.5 := by linarith [hy.1]
  have hh := last_tail h1 h2 (last_omega h1) (last_cdf h1) (last_mean hk hg 3.5 y)
  rw [sub_sub_cancel] at hh
  exact (zoneLastScalar_iff (momentZoneF_pos hk _ _)).mpr hh

theorem zone_exit_grid {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    0 < zoneExit (momentZoneG gridRate) y 3.5 :=
  zone_exit_positive (momentZoneG_kernel gridRate_valid) (momentZoneG_mono gridRate_valid) hy

end Selection
