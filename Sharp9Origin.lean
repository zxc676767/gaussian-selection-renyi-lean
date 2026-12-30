import TiltRatio
import NearAnchor

/-! Shifted reverse hazards for either sign of the displacement.
The support line of the Mills-coordinate graph at the origin has
monotone secant slopes. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp9_tangent {a b : ℝ} (h : a < b) :
    millsSlope a * (millsL b - millsL a) < millsQ b - millsQ a := by
  have hmono : StrictMonoOn (fun t => millsQ t - millsSlope a * millsL t) (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro t _
      exact ((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope a))).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope a))).deriv]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (millsSlope_strict ht) (millsV_pos t))
  have hs := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  dsimp only at hs
  linarith only [hs]

theorem sharp9_convex {d : ℝ} (hd : d ≠ 0) :
    StrictConvexOn ℝ (Ioi 0) (millsW d) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
    (fun _ hu => (millsW_deriv d hu).continuousAt.continuousWithinAt)
  intro u hu
  have hp : 0 < u := interior_subset hu
  have h := (shiftedSlope_deriv d (millsX u)).comp u (millsX_deriv hp)
  have he : deriv (millsW d) =ᶠ[𝓝 u] shiftedSlope d ∘ millsX := by
    filter_upwards [lt_mem_nhds hp] with z hz
    exact (millsW_deriv d hz).deriv
  change 0 < deriv (deriv (millsW d)) u
  rw [(h.congr_of_eventuallyEq he).deriv]
  apply mul_pos _ (inv_pos.mpr (millsV_pos _))
  apply div_pos _ (millsV_pos _)
  apply mul_pos (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _))
  rcases lt_or_gt_of_ne hd with h|h
  · exact sub_pos.mpr (sharp9_tangent (show millsX u < millsX u - d by linarith only [h]))
  exact sub_pos.mpr (millsQ_tangent (sub_lt_self _ h))

theorem sharp9_bot (d : ℝ) : Tendsto (shiftedHazard d) atBot (𝓝 1) := by
  have ho : Tendsto gaussianOmega atBot atTop := by
    apply tendsto_atTop_mono _ tendsto_neg_atBot_atTop
    intro t
    have he := millsL_pos t
    unfold millsL at he
    linarith only [he]
  have hsub : Tendsto (fun t : ℝ => t-d) atBot atBot :=
    tendsto_atBot.2 (fun t => (eventually_le_atBot (t+d)).mono fun _ h => by linarith)
  have hu := ((millsL_left_limit.comp hsub).sub millsL_left_limit).add_const d
  have hd := (hu.mul (tendsto_inv_atTop_zero.comp ho)).add_const 1
  rw [mul_zero,zero_add] at hd
  apply hd.congr
  intro t
  simp only [Function.comp_apply,millsL,shiftedHazard]
  field_simp [(gaussianOmega_pos t).ne']
  ring

theorem sharp9_slope (d : ℝ) : Monotone (fun u => (shiftedHazard d u-1)/millsL u) := by
  intro a b hab
  rcases hab.eq_or_lt with h|h
  · rw [h]
  by_cases hd : d = 0
  · simp [hd,shiftedHazard,div_self (gaussianOmega_pos _).ne']
  rw [div_le_div_iff₀ (millsL_pos _) (millsL_pos _)]
  have hs := tendsto_const_nhds (x := shiftedHazard d a) (f := atBot (α := ℝ))
  have hh := (hs.sub (sharp9_bot d)).mul_const (millsL b-millsL a)
  have ht := (millsL_left_limit.const_sub (millsL a)).const_mul (shiftedHazard d b-shiftedHazard d a)
  have he : (shiftedHazard d a-1)*(millsL b-millsL a) ≤
      (shiftedHazard d b-shiftedHazard d a)*(millsL a-0) := by
    refine le_of_tendsto_of_tendsto hh ht ?_
    filter_upwards [eventually_lt_atBot a] with t ht
    have hc := (sharp9_convex hd).convexOn.slope_mono_adjacent
      (mem_Ioi.mpr (millsL_pos t)) (mem_Ioi.mpr (millsL_pos b)) (millsL_strict ht) (millsL_strict h)
    rw [div_le_div_iff₀ (sub_pos.mpr (millsL_strict ht)) (sub_pos.mpr (millsL_strict h))] at hc
    simpa only [millsW,millsX_l] using hc
  linarith only [he]

end Selection
