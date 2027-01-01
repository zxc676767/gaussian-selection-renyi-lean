import Clip10IBP
import Canonical

/-! Gaussian integration by parts on the line for differentiable
functions of polynomial growth with a derivative of polynomial growth. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem stein18_weight {f : ℝ → ℝ} (hf : Pg9 f) :
    Integrable (fun t => gaussianPDFReal 0 1 t * f t) := by
  rw [← clip10_base]
  exact cap10_int cap10_normal.offset cap10_normal.mono cap10_normal.nn
    ⟨1,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩ hf

theorem stein18_line {f g : ℝ → ℝ} (hf : Pg9 f) (hg : Pg9 g)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    (∫ t, t * f t ∂gaussianReal 0 1) = ∫ t, g t ∂gaussianReal 0 1 := by
  let p := gaussianPDFReal 0 1
  have hh (t : ℝ) : HasDerivAt (fun x => p x * f x)
      (p t * g t - p t * (t * f t)) t := by
    convert (standardPDF_deriv t).mul (hd t) using 1
    unfold p
    ring
  have hi := stein18_weight (Pg9.arg.mul hf)
  have hj := stein18_weight hg
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hh (hj.sub hi) (stein18_weight hf)
  rw [integral_sub hj hi,sub_eq_zero] at he
  rw [clip10_integral,clip10_integral]
  exact he.symm

end Selection
