import ScoreDeriv
import SecantStationary

/-! The first score in the stationary three-level test from the
actual Gaussian integral, without a differentiability hypothesis on J. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def gaussianM (p c : Fin n → ℝ) (x : ℝ) : ℝ :=
  deriv (gaussianJ p c) (-x) / gaussianJ p c (-x)

theorem gaussianM_pos (hp : Law p) (c : Fin n → ℝ) (x : ℝ) : 0 < gaussianM p c x :=
  div_pos (gaussianJ_deriv_pos hp c _) (gaussianJ_pos hp c _)

theorem gaussianM_continuous (hp : Law p) (c : Fin n → ℝ) : Continuous (gaussianM p c) :=
  ((gaussianJ_deriv_continuous hp c).comp continuous_neg).div
    ((gaussianJ_differentiable hp c).continuous.comp continuous_neg)
    (fun _ => (gaussianJ_pos hp c _).ne')

theorem gaussianLogGap_deriv (hp : Law p) (c : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (logGap (gaussianJ p c)) (gaussianM p c x) x := by
  have hd := ((gaussianJ_differentiable hp c (-x)).hasDerivAt.log
    (gaussianJ_pos hp c (-x)).ne').comp x (hasDerivAt_id' x).neg
  have he : logGap (gaussianJ p c) =
      (fun t => log (gaussianJ p c 0) - log (gaussianJ p c (-t))) := by
    ext t
    exact log_div (gaussianJ_pos hp c 0).ne' (gaussianJ_pos hp c (-t)).ne'
  rw [he]
  simpa only [gaussianM, Function.comp_def, mul_neg_one, neg_neg] using
    hd.const_sub (log (gaussianJ p c 0))

/-- Only the derivative of m, derivative of curvature, and the two scalar
inequalities (plus positive curvature bounded by one) remain analytic inputs. -/
theorem AffinePricing.gaussian_three_levels {v : Fin n → ℝ} {β T η : ℝ} {c d : ℝ → ℝ}
    (h : AffinePricing (gaussianJ p v) p v β T η) (hp : Law p)
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt (gaussianM p v) (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hcurve : ∀ t : ℝ, 0 < t → 0 < c t ∧ c t < 1)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianM p v t * d t < 2 * (c t)^2)
    (hlong : ∀ t : ℝ, 0 < t → 5 ≤ gaussianM p v t → gaussianM p v t - t ≤ 5/4 →
      logGap (gaussianJ p v) t < (gaussianM p v t)^2 * log (1+t/gaussianM p v t)) :
    ((positiveSupport p).image p).card ≤ 3 :=
  h.three_levels_of_regions (fun t _ => gaussianLogGap_deriv hp v t) hm hc
    (fun t _ => gaussianM_pos hp v t) hcurve hshort hlong

end Selection
