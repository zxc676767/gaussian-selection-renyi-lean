import Run18SteinLine
import Canonical

/-! Orthogonality and the normalization of standard Gaussian coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem bridge18_sq :
    (∫ t : ℝ, t*t ∂gaussianReal 0 1) = 1 := by
  have h := stein18_line Pg9.arg (Pg9.cn 1) (fun t => hasDerivAt_id' t)
  simpa using h

theorem bridge18_pair {m : ℕ} (i j : Fin m) :
    Integrable (fun z => z i * z j) (gaussianSpace m) ∧
      (∫ z, z i*z j ∂gaussianSpace m) = if i = j then 1 else 0 := by
  letI : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
  have hi := (canonical_scores m).1
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    have hm : Measurable (fun z : Fin m → ℝ => z i) := measurable_pi_apply _
    have hf : Measurable (fun t : ℝ => t*t) := measurable_id'.mul measurable_id'
    constructor
    · apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
      rw [canonical_map]
      exact clip10_int (Pg9.arg.mul Pg9.arg)
    · rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, canonical_map, bridge18_sq]
  have h := (canonical_indep m).indepFun he
  refine ⟨h.integrable_mul (hi i) (hi j),?_⟩
  rw [if_neg he]
  exact (h.integral_mul_of_integrable (hi i) (hi j)).trans
    (by rw [(canonical_scores m).2.1 i, zero_mul])

end Selection
