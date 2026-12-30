import TiltMean
import TiltNormalize
import TiltFloor

/-! A direct comparison with a fixed power. No root search in the
replacement family is needed, and the mean comparison is strict. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ}

theorem tilt_replacement (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x)
    (he : r * gaussianOmega (gaussianM p v x-x) = gaussianM p v x) :
    gaussianJ p v 0 / gaussianJ p v (-x) ≤
      (1/r) / (∫ t, tiltD (tiltR r) x t) := by
  have hx' : 0 < x := by linarith
  have hK : Continuous (gaussianK p v) :=
    continuous_iff_continuousAt.mpr fun t => (fisher_K_deriv p v t).continuousAt
  have hu (t : ℝ) : gaussianK p v t ≤ gaussianPhi t := by
    obtain ⟨i,hi,hv'⟩ := ht
    simpa only [hv',sub_zero] using gaussianK_le hi v t
  have hpos := gaussianJ_pos hp v (-x)
  have hr' := tiltD_positive (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hx'.le
  have hJ (z : ℝ) : (∫ t, tiltD (gaussianK p v) z t) = gaussianJ p v (-z) := by
    simp only [tiltD,gaussianJ,sub_neg_eq_add]
  have hm := tiltR_mean hr hx he
  have he' := tilt_compare (f := gaussianK p v) (g := tiltR r) hx' hpos hr'
    (fun _ _ _ hab hbc => tiltR_cross hv r hpos hr' hab hbc)
    (tiltD_int hK (long_K_pos p v) hu hx'.le)
    (tiltD_int (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hx'.le)
    (tiltD_moment hK (long_K_pos p v) hu hx)
    (tiltD_moment (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hx)
    (tiltD_int hK (long_K_pos p v) hu (le_refl 0))
    (tiltD_int (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) (le_refl 0))
    (hJ x) rfl (by
      rw [← tiltK_mean hp ht hx,mul_div_cancel_right₀ _ hpos.ne']
      exact (lt_div_iff₀ hr').mpr hm)
  rwa [hJ,neg_zero,tiltR_mass hr] at he'

theorem tilt_power_bound (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    {x m r : ℝ} (hx : 1 ≤ x) (hm : gaussianM p v x = m)
    (he : r * gaussianOmega (m-x) = m) :
    1 ≤ r ∧ logGap (gaussianJ p v) x ≤
      m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) := by
  have hu := long_reverse_bound hp v x
  rw [hm] at hu
  have hr : 1 ≤ r := by
    obtain ⟨i,hi,hv'⟩ := ht
    have hh := Finset.single_le_sum (f := fun j => gaussianOmega (m-x-v j))
      (fun j _ => (gaussianOmega_pos _).le) (mem_positiveSupport.mpr hi)
    simp only [hv',sub_zero] at hh
    apply le_of_mul_le_mul_right _ (gaussianOmega_pos (m-x))
    rw [he,one_mul]
    exact hh.trans hu
  refine ⟨hr,?_⟩
  have hr' : 0 < r := by linarith
  have hh := tilt_replacement hp hv ht hr hx (by rw [hm];exact he)
  have hl := tilt_floor hr (by linarith : 0 ≤ x) he
  have hc := div_le_div_of_nonneg_left (show 0 ≤ 1/r by positivity)
    (show 0 < exp (-(m^2)/2-r*normalLoss (m-x))/√(1+r) by positivity) hl
  have hw := log_le_log (div_pos (gaussianJ_pos hp v 0) (gaussianJ_pos hp v (-x)))
    (hh.trans hc)
  rw [log_div (show (1:ℝ)/r ≠ 0 by positivity) (by positivity),log_div one_ne_zero hr'.ne',log_one,
    log_div (exp_pos (-(m^2)/2-r*normalLoss (m-x))).ne' (by positivity), log_exp,log_sqrt (by positivity)] at hw
  have hs : m*hazardScale (m-x) = r*normalLoss (m-x) := by
    unfold hazardScale
    rw [← mul_div_assoc, div_eq_iff (gaussianOmega_pos _).ne']
    linarith only [congrArg (· * normalLoss (m-x)) he]
  rw [hs,logGap]
  linarith only [hw]

end Selection
