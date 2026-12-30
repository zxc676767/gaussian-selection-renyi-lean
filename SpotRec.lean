import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

/-! Logarithmic differentiation of a gamma ratio and its shift relation. -/
noncomputable section
open Real Set
namespace Selection

def spotPsi (x : ℝ) := deriv (log ∘ Gamma) x
def spotG (θ x : ℝ) := x * (spotPsi (x+θ) - spotPsi x)
def spotF (θ x : ℝ) := θ*(x+1)/(x+θ)
def spotLog (θ t : ℝ) := log (Gamma (exp t+θ)) - log (Gamma (exp t))

theorem spot_log_gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (log ∘ Gamma) (spotPsi x) x := by
  apply DifferentiableAt.hasDerivAt
  have hd : DifferentiableAt ℝ Gamma x := differentiableAt_Gamma
    (fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  exact hd.log (Gamma_pos_of_pos hx).ne'

theorem spotPsi_mono : MonotoneOn spotPsi (Ioi 0) :=
  convexOn_log_Gamma.monotoneOn_deriv (fun _ hx => (spot_log_gamma hx).differentiableAt)

theorem spotPsi_shift {x : ℝ} (hx : 0 < x) : spotPsi (x+1) = 1/x + spotPsi x := by
  have h₁ := (spot_log_gamma (show 0 < x+1 by linarith)).comp x
    ((hasDerivAt_id' x).add_const 1)
  have h₂ := (hasDerivAt_log hx.ne').add (spot_log_gamma hx)
  have hh : HasDerivAt (fun y => (log ∘ Gamma) (y+1)) (x⁻¹ + spotPsi x) x := by
    apply h₂.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    change 0 < t at ht
    simp only [Function.comp_apply,Gamma_add_one ht.ne',
      log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
  simpa only [mul_one, one_div] using h₁.unique hh

variable {θ x : ℝ}

theorem spotG_bounds (ht : 0 < θ) (hu : θ < 1) (hx : 0 < x) :
    0 ≤ spotG θ x ∧ spotG θ x ≤ 1 := by
  have he := add_pos hx ht
  have h1 := spotPsi_mono (mem_Ioi.mpr hx) (mem_Ioi.mpr he) (by linarith)
  have h2 := spotPsi_mono (mem_Ioi.mpr he)
    (mem_Ioi.mpr (show 0 < x+1 by linarith)) (by linarith)
  rw [spotPsi_shift hx] at h2
  refine ⟨mul_nonneg hx.le (sub_nonneg.mpr h1),?_⟩
  unfold spotG
  apply le_trans (mul_le_mul_of_nonneg_left (show spotPsi (x+θ)-spotPsi x ≤ 1/x by linarith) hx.le)
  rw [one_div,mul_inv_cancel₀ hx.ne']

theorem spotG_rec (ht : 0 < θ) (hx : 0 < x) :
    (x+1)*spotG θ x = spotF θ x + x*spotG θ (x+1) := by
  have h := add_pos hx ht
  unfold spotG spotF
  rw [show x+1+θ=x+θ+1 by ring,spotPsi_shift hx,spotPsi_shift h]
  field_simp
  ring

theorem spotLog_deriv (ht : 0 < θ) (t : ℝ) :
    HasDerivAt (spotLog θ) (spotG θ (exp t)) t := by
  convert ((spot_log_gamma (add_pos (exp_pos t) ht)).comp t
    ((hasDerivAt_exp t).add_const θ)).sub
    ((spot_log_gamma (exp_pos t)).comp t (hasDerivAt_exp t)) using 1
  unfold spotG
  ring

end Selection
