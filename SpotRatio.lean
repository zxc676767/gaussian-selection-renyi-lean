import SpotRec
import Mathlib.Analysis.Convex.Slope

/-! Transition exponents, written for a real index k > 1. -/
noncomputable section
open Real Set
namespace Selection

def spotMass (θ x : ℝ) := Gamma (x+θ) / Gamma x

def spotQ (θ a k : ℝ) :=
  θ * log (k/(k-1)) / log (spotMass θ (k*a) / spotMass θ ((k-1)*a))

theorem spotMass_pos {θ x : ℝ} (ht : 0 < θ) (hx : 0 < x) :
    0 < spotMass θ x :=
  div_pos (Gamma_pos_of_pos (add_pos hx ht)) (Gamma_pos_of_pos hx)

theorem spotLog_eval {θ x : ℝ} (ht : 0 < θ) (hx : 0 < x) :
    spotLog θ (log x) = log (spotMass θ x) := by
  rw [spotLog,exp_log hx,spotMass,log_div (Gamma_pos_of_pos (add_pos hx ht)).ne'
    (Gamma_pos_of_pos hx).ne']

theorem spotQ_slope {θ a k : ℝ} (ht : 0 < θ) (ha : 0 < a) (hk : 1 < k) :
    spotQ θ a k = θ / slope (spotLog θ) (log ((k-1)*a)) (log (k*a)) := by
  have hx := mul_pos (sub_pos.mpr hk) ha
  have k0 : 0 < k := by linarith
  have hy := mul_pos k0 ha
  rw [spotQ, slope_def_field,spotLog_eval ht hy,spotLog_eval ht hx,
    log_div (spotMass_pos ht hy).ne' (spotMass_pos ht hx).ne',
    log_div k0.ne' (sub_pos.mpr hk).ne',log_mul k0.ne' ha.ne',log_mul (sub_pos.mpr hk).ne' ha.ne',
    add_sub_add_right_eq_sub,div_div_eq_mul_div]

theorem spot_log_order {a k : ℝ} (ha : 0 < a) (hk : 1 < k) :
    log ((k-1)*a) < log (k*a) :=
  log_lt_log (mul_pos (sub_pos.mpr hk) ha) (mul_lt_mul_of_pos_right (by linarith) ha)

end Selection
