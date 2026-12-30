import Osc9Localization
import Pg9Functions
import Pg9Integral

/-! First-variation test in the low-score region for normalized monotone
tilts. The centering identity and the moment threshold are derived. -/
noncomputable section
open Set MeasureTheory
namespace Selection

theorem pg9_variation {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t) [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (l : ℝ) {F : ℝ → ℝ} (hF : F = osc9Variation m q (osc9D m q r) l)
    (hh : Osc9Hinges (osc9Measure x p) F (osc9Z x)) :
    (∫ t, F t ∂osc9Measure x p = 0) ∧
    {t : ℝ | F t = 0}.encard ≤ 3 ∧
    (∀ t, (∃ u < t, 0 < p u) → 0 < hinge9B (osc9Measure x p) F (osc9Z x) t) ∧
    ((∫ t, F t*osc9Z x t ∂osc9Measure x p) = 0 →
      ∫ t, F t*gaussianOmega (t-x) ∂osc9Measure x p < 0) := by
  subst F
  have hf := pg9_F m q (osc9D m q r) l
  exact osc9_localization hx hp hn (Pg9.arg.integral hx hp hn hb)
    (pg9_L.integral hx hp hn hb) (pg9_Q.integral hx hp hn hb) (pg9_R.integral hx hp hn hb)
    he hg hr l rfl ((hf.mul (pg9_Z x)).integral hx hp hn hb)
    ((hf.mul (pg9_shift x)).integral hx hp hn hb) hh

end Selection
