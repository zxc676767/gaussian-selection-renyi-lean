import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith

/-! A two-boundary version of Cauchy's formula for unit-circle data. -/
noncomputable section
open Complex Set Metric Function
open scoped Real Topology
namespace Selection

def ringMean (R : ℝ) (F : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(0,R), F z

def ringPot (R : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ringMean R (fun z => (z-w)⁻¹ * F z)

structure RingAnalytic (R A : ℝ) (F : ℂ → ℂ) : Prop where
  gt : 1 < R
  cont : ContinuousOn F (closedBall 0 R \ ball 0 R⁻¹)
  diff : ∀ z ∈ ball 0 R \ closedBall 0 R⁻¹, DifferentiableAt ℂ F z
  bound : ∀ z : ℂ, ‖z‖ = R ∨ ‖z‖ = R⁻¹ → ‖F z‖ ≤ A

variable {F : ℂ → ℂ} {R A : ℝ} {w : ℂ}

theorem ring_inv_lt (h : 1 < R) : R⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ h

theorem ring_sphere_norm {z : ℂ} (h : z ∈ sphere (0:ℂ) R) : ‖z‖ = R := by
  simpa only [mem_sphere,dist_zero_right] using h

theorem ring_inv_cont (hw : ‖w‖ = 1) (h : R ≠ 1) :
    ContinuousOn (fun z : ℂ => (z-w)⁻¹) (sphere 0 R) :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun _ hz => sub_ne_zero.mpr fun he =>
    h ((ring_sphere_norm hz).symm.trans ((congrArg norm he).trans hw))

theorem ring_dslope_eq (hr : 0 < R) (hw : ‖w‖ = 1) (h : R ≠ 1)
    (hf : ContinuousOn F (sphere 0 R)) :
    ringMean R (dslope F w) = ringPot R F w - F w * ringMean R (fun z => (z-w)⁻¹) := by
  have hc := ring_inv_cont hw h
  have he : EqOn (dslope F w) (fun z => (z-w)⁻¹ * F z - F w * (z-w)⁻¹) (sphere 0 R) := by
    intro z hz
    have hne : z ≠ w := fun e => h ((ring_sphere_norm hz).symm.trans ((congrArg norm e).trans hw))
    calc
      dslope F w z = (z-w)⁻¹ • (F z-F w) := update_of_ne hne ..
      _ = _ := by rw [smul_eq_mul];ring
  unfold ringPot ringMean
  rw [circleIntegral.integral_congr hr.le he,
    circleIntegral.integral_sub ((hc.mul hf).circleIntegrable hr.le)
      ((continuousOn_const.mul hc).circleIntegrable hr.le),circleIntegral.integral_const_mul]
  ring

theorem ring_inner_zero (hr : 1 < R) (hw : ‖w‖ = 1) :
    ringMean R⁻¹ (fun z => (z-w)⁻¹) = 0 := by
  have hr0 : 0 < R := lt_trans zero_lt_one hr
  have hd : ∀ z ∈ closedBall (0:ℂ) R⁻¹,
      DifferentiableAt ℂ (fun z => (z-w)⁻¹) z := by
    intro z hz
    have hz' : ‖z‖ ≤ R⁻¹ := by simpa only [mem_closedBall,dist_zero_right] using hz
    exact ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr
      (fun he => (hz'.trans_lt (ring_inv_lt hr)).ne ((congrArg norm he).trans hw))))
  have he := circleIntegral_eq_zero_of_differentiable_on_off_countable
    (inv_pos.mpr hr0).le (countable_empty : (∅ : Set ℂ).Countable)
    (f := fun z => (z-w)⁻¹) (c := 0)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ball_subset_closedBall hz.1))
  rw [ringMean,he,mul_zero]

theorem RingAnalytic.boundary (hf : RingAnalytic R A F) {r : ℝ}
    (hr : r = R ∨ r = R⁻¹) : ContinuousOn F (sphere 0 r) := by
  apply hf.cont.mono
  intro z hz
  have ht := (ring_inv_lt hf.gt).trans hf.gt
  have hs := ring_sphere_norm hz
  simp only [mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_lt,hs]
  rcases hr with rfl|rfl <;> exact ⟨by linarith,by linarith⟩

theorem RingAnalytic.formula (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) :
    ringPot R F w - ringPot R⁻¹ F w = F w := by
  have h := hf.gt
  have hr : 0 < R := zero_lt_one.trans h
  have hi := ring_inv_lt h
  have hn : w ∈ ball (0:ℂ) R \ closedBall 0 R⁻¹ := by
    simpa only [mem_diff,mem_ball,mem_closedBall,dist_zero_right,hw,not_le] using And.intro h hi
  have hm : closedBall (0:ℂ) R \ ball 0 R⁻¹ ∈ 𝓝 w := by
    filter_upwards [((continuousAt_id (x := w)).norm.eventually (gt_mem_nhds (show ‖w‖ < R by rw [hw];exact h))),
      ((continuousAt_id (x := w)).norm.eventually (lt_mem_nhds (show R⁻¹ < ‖w‖ by rw [hw];exact hi)))] with z hz hz'
    simp only [mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact ⟨le_of_lt hz,le_of_lt hz'⟩
  have eq : ringMean R (dslope F w) = ringMean R⁻¹ (dslope F w) := by
    unfold ringMean
    congr 1
    apply circleIntegral_eq_of_differentiable_on_annulus_off_countable (inv_pos.mpr hr)
      (hi.trans h).le (countable_singleton w)
      ((continuousOn_dslope hm).mpr ⟨hf.cont,hf.diff _ hn⟩)
    intro z hz
    exact (differentiableAt_dslope_of_ne (show z ≠ w from hz.2)).mpr (hf.diff z hz.1)
  have houter : ringMean R (fun z => (z-w)⁻¹) = 1 := by
    rw [ringMean,circleIntegral.integral_sub_inv_of_mem_ball hn.1,inv_mul_cancel₀]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  rw [ring_dslope_eq hr hw h.ne' (hf.boundary (Or.inl rfl)),
    ring_dslope_eq (inv_pos.mpr hr) hw hi.ne (hf.boundary (Or.inr rfl)),
    ring_inner_zero h hw,houter,mul_one,mul_zero,sub_zero] at eq
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))

end Selection
