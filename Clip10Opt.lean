import Clip10Compare
import Clip10Translate

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_max {f : ℝ → ℝ} (hm : Monotone f) (hf : LipschitzWith 1 f)
    (hz : (∫ t, f t ∂gaussianReal 0 1) = 0) (a : ℝ)
    (hv : (∫ t, (f t)^2 ∂gaussianReal 0 1) = clip10Var a) :
    (∫ t, (f t)^3 ∂gaussianReal 0 1) ≤ clip10Third a := by
  have hg := clip10_pg hf
  have he : (∫ t, (f t+clip10U a)^2 ∂gaussianReal 0 1) = clip10V a := by
    rw [clip10_translate_sq hg hz,hv,clip10Var,sub_add_cancel]
  have h := clip10_compare (fun _ _ h => add_le_add_right (hm h) (clip10U a))
    (clip10_translate hf _) a he
  rw [clip10_translate_cube hg hz,hv,clip10Var] at h
  unfold clip10Third
  linarith only [h]

end Selection
