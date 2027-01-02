import Run18ScaleShiftFactor
import Run18ScaleJetResult
import Upper17Mix

/-! The three-factor Gaussian integrands satisfy the derivative bounds for every multiplicity and every real direction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleshift18_result (k l m : ℕ) (a b c : ℝ) :
    ∃ M, ScaleJet18
      (fun t d => (upper17Mix k l m (a*d) (b*d) (c*d) t).re) M := by
  obtain ⟨_,ha⟩ := scaleshift18_factor a
  obtain ⟨_,hb⟩ := scaleshift18_factor b
  obtain ⟨_,hc⟩ := scaleshift18_factor c
  simp_rw [upper17_mix_apply]
  exact scalejet18_result ha hb hc k l m

end Selection
