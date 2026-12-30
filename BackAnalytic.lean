import LongWindow

/-! The inverse parametrization of the Gaussian score curve. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {u : Fin n → ℝ}

def scoreCurve (u c : Fin n → ℝ) (β x : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  gaussianM u c x * exp (β*t) / gaussianM u c (a t)

theorem scoreCurve_back (hu : Law u) (c : Fin n → ℝ) (β x : ℝ) (a : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (1 / gaussianM u c (a t)) t) :
    HasDerivAt a (scoreCurve u c β x a t * exp (-(β*t)) / gaussianM u c x) t ∧
    HasDerivAt (scoreCurve u c β x a)
      (scoreCurve u c β x a t *
        (β - deriv (gaussianM u c) (a t) / (gaussianM u c (a t))^2)) t := by
  have hm := (gaussianM_pos hu c (a t)).ne'
  have hx := (gaussianM_pos hu c x).ne'
  constructor
  · convert ha using 1
    rw [scoreCurve,exp_neg]
    field_simp [(exp_pos (β*t)).ne']
    ring
  have hg := (((gaussianM_smooth hu c).1 (a t)).hasDerivAt.comp t ha)
  have he := ((hasDerivAt_id' t).const_mul β).exp.const_mul (gaussianM u c x)
  convert he.div hg hm using 1
  unfold scoreCurve
  simp only [Function.comp_def]
  field_simp
  ring

end Selection
