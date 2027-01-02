import Run18MassCostSigned
import Run18MassCostEnvelope

/-! The two positive parts give the exact Gaussian cost at any finite signed offset, including the uniform mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

def masscost18C (m : ℕ) (a : ℝ) :=
  orbit11UniformWidth (1+m) - ∫ x in Ioi (0:ℝ), masscost18L (masscost18F m) a x

theorem masscost18_result (hm : 0 < m) (d : ℝ) :
    IntegrableOn (masscost18L (masscost18F m) (masscost18F m d)) (Ioi 0) ∧
      masscost18C m (masscost18F m d) = twinray18W 1 m d := by
  have hc : Continuous (masscost18F m) :=
    continuous_iff_continuousAt.mpr fun x => (masscost18_regular m x).continuousAt
  obtain ⟨hi,he⟩ := masscost18_signed (masscost18_strict hm).monotone hc
    (w:=twinray18W 1 m) (masscost18_deriv hm) d
  refine ⟨hi,?_⟩
  rw [masscost18C,he,masscost18_origin,sub_sub_cancel]

end Selection
