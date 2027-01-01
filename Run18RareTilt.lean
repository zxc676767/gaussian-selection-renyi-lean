import Run18MixJoint
import Mathlib.Probability.Integration
import Mathlib.Probability.Distributions.Gaussian
import Canonical

noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

def rare18Tilt (a x : ℝ) := exp (a*x-a^2)

variable {n : ℕ} {i j : Fin n}

set_option maxHeartbeats 550000 in
theorem rare18_tilt (i : Fin n) (a : ℝ) :
    Integrable (fun x => rare18Tilt a (x i)) (gaussianSpace n) ∧
      (∫ x, rare18Tilt a (x i) ∂gaussianSpace n) = exp (-a^2/2) := by
  have h : (∫ x, exp (a*x i) ∂gaussianSpace n) = exp (a^2/2) := by
    simpa [mgf] using mgf_gaussianReal (canonical_map n i) a
  have ht : (∫ x, rare18Tilt a (x i) ∂gaussianSpace n) = exp (-a^2/2) := by
    simp_rw [rare18Tilt,sub_eq_add_neg,exp_add,mul_comm _ (exp (-a^2))]
    have h' := integral_smul (μ := gaussianSpace n) (exp (-a^2)) (fun x => exp (a*x i))
    simp only [smul_eq_mul] at h'
    rw [h',h,←exp_add]
    congr 1
    ring
  refine ⟨?_,ht⟩
  by_contra hu
  exact (exp_pos _).ne' (ht.symm.trans (integral_undef hu))

theorem rare18_pair (h : i ≠ j) (a c : ℝ) :
    Integrable (fun x => rare18Tilt a (x i)*rare18Tilt c (x j)) (gaussianSpace n) ∧
    (∫ x, rare18Tilt a (x i)*rare18Tilt c (x j) ∂gaussianSpace n) =
      exp (-a^2/2)*exp (-c^2/2) := by
  have hm (t : ℝ) : Measurable (rare18Tilt t) := by unfold rare18Tilt;fun_prop
  have hi : IndepFun (fun x => rare18Tilt a (x i)) (fun x => rare18Tilt c (x j))
      (gaussianSpace n) := ((canonical_indep n).indepFun h).comp (hm a) (hm c)
  obtain ⟨ha,he⟩ := rare18_tilt i a
  obtain ⟨hc,hf⟩ := rare18_tilt j c
  exact ⟨hi.integrable_mul ha hc,(hi.integral_mul_of_integrable ha hc).trans
    (congrArg₂ (·*·) he hf)⟩

end Selection
