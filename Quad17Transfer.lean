import Quad17Rule
import Quad17Integrand

noncomputable section
open Set MeasureTheory Metric ProbabilityTheory
namespace Selection

variable {x w : ℕ → ℝ}

theorem quad17_transfer (hq : Quad17Rule x w)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0:ℂ) 1, ‖F z‖ ≤ 10000)
    {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t : ℝ, F t = (f t:ℂ)) :
    |(∫ t in -(1/2)..1/2, f t) - quad17Sum x w f| ≤ 1/10^32 := by
  have ha (u : ℝ) (hu : |u| ≤ 1/2) :
      |f u - quad17Poly F 128 u| ≤ 2*10000*(1/2)^128 := by
    simpa only [he,Complex.ofReal_re] using
      quad17_taylor (by norm_num : (0:ℝ) ≤ 10000) hf hb 128 hu
  have hg : Continuous (quad17Poly F 128) := by unfold quad17Poly; fun_prop
  have h1 := abs_le.mp (quad17_int_error (hc.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) ha)
  have h2 := abs_le.mp (quad17_poly_error hq hb)
  have h3 := abs_le.mp (quad17_sum_error hq ha)
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3]

def quad17G (a b t : ℝ) := d17Weight t * gaussianPhi (t+a) * gaussianPhi (t+b)

theorem quad17_cont (a b : ℝ) : Continuous (quad17G a b) := by
  have hl : Continuous millsL := continuous_iff_continuousAt.mpr
    fun t => (millsL_deriv t).continuousAt
  have hw : Continuous d17Weight :=
    (continuous_iff_continuousAt.mpr (fun t => (standardPDF_deriv t).continuousAt)).mul hl
  have hc : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  exact (hw.mul (hc.comp (continuous_id.add continuous_const))).mul
    (hc.comp (continuous_id.add continuous_const))

theorem quad17_disk {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) {r : ℝ} (hr : |r| ≤ 14) :
    |((r:ℂ)+z).im| ≤ 1 ∧ ‖(r:ℂ)+z‖ ≤ 16 := by
  have hn : ‖z‖ ≤ 1 := by simpa using mem_closedBall.mp hz
  constructor
  · simpa using (Complex.abs_im_le_abs z).trans hn
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hr,hn]

/-- A single width-one interval, with a uniform error independent
of the other two real shifts. -/
theorem quad17_local (hq : Quad17Rule x w) (a b r : ℝ) (hr : |r| ≤ 14) :
    |(∫ t in (r-1/2)..(r+1/2), quad17G a b t) -
      quad17Sum x w (fun u => quad17G a b (r+u))| ≤ 1/10^32 := by
  let F := fun z : ℂ => quad17Integrand a b ((r:ℂ)+z)
  have hf : DifferentiableOn ℂ F (closedBall 0 1) := by
    intro z hz
    exact ((quad17_diff a b (quad17_disk hz hr).1).comp z
      (differentiableAt_id.const_add (r:ℂ))).differentiableWithinAt
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ‖F z‖ ≤ 10000 := by
    obtain ⟨h1,h2⟩ := quad17_disk (sphere_subset_closedBall hz) hr
    exact quad17_bound _ _ h1 h2
  have he (u : ℝ) : F u = (quad17G a b (r+u):ℂ) := by
    simp only [F,←Complex.ofReal_add,quad17_real,quad17G]
  have hh := quad17_transfer hq hf hb ((quad17_cont a b).comp
    (continuous_const.add continuous_id)) he
  simp only [Function.comp_def,id_eq,intervalIntegral.integral_comp_add_left,
    ←sub_eq_add_neg] at hh
  exact hh

end Selection
