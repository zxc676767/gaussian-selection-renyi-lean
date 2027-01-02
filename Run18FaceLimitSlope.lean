import Run18FaceLimitLower
import Run18FaceLimitUpper
import Run18FaceLimitShape
import Run18FaceLimitValue

/-! Computing the limiting logarithmic secant without taking a limit of derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n j : ℕ} {p : ℝ → Fin n → ℝ}
  {a y z t d x : ℝ → ℝ}

theorem facelimit18_center (j : ℕ) :
    gaussianJ (nearUniform (j+1)) 0 0 = continuity18R j := by
  rw [continuity18R, eq_div_iff (by positivity),mul_comm]
  simpa only [Nat.cast_succ] using rank_J (Nat.succ_pos j)

theorem facelimit18_slope (hj : 0 < j) (hd : Tendsto d (𝓝[>] 1) (𝓝 0))
    (hx : Tendsto x (𝓝[>] 1) atTop)
    (hy : Tendsto y (𝓝[>] 1) (𝓝 (continuity18R j)))
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Law (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s))
    (he : ∀ᶠ s in 𝓝[>] (1:ℝ), Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s)
      (d s) (x s) (t s)) :
    Tendsto (fun s => (log (a s)-log (y s))/d s) (𝓝[>] 1) (𝓝 (rankMean (j+1))) := by
  let g := fun s w => log (winning18J j (n-j-1) (d s) (x s) w)
  have hc : ∀ᶠ s in 𝓝[>] (1:ℝ), ConcaveOn ℝ univ (g s) ∧ 0 < d s := by
    filter_upwards [ho,he] with s hs H
    exact ⟨facelimit18_concave hs.1 hs.2 (H.gap.trans H.farther),H.gap⟩
  have hu : Tendsto (fun s => g s (-d s)) (𝓝[>] 1)
      (𝓝 (log (gaussianJ (nearUniform (j+1)) 0 0))) := by
    have hr : 0 < continuity18R j := by unfold continuity18R; positivity
    rw [facelimit18_center]
    refine ((Real.continuousAt_log hr.ne').tendsto.comp hy).congr' ?_
    filter_upwards [he] with s H
    rw [Function.comp_apply,H.middle]
  have hg := facelimit18_log hj (n-j-1) hd hx
  have ht : Tendsto (fun s => (g s 0 - g s (-d s))/d s) (𝓝[>] 1) (𝓝 (rankMean (j+1))) :=
    tendsto_order.mpr ⟨fun _ h => facelimit18_lower (facelimit18_deriv j) hg hc h,
      fun _ h => facelimit18_upper (facelimit18_deriv j) hg hc hd hu h⟩
  refine ht.congr' ?_
  filter_upwards [he] with s H
  rw [H.head,H.middle]

end Selection
