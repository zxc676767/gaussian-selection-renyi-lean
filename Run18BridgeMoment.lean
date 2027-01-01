import Run18BridgeTransfer
import Run18BridgeSquare
import Run18GibbsEnergy

/-! The increment hypothesis can be checked in the original sample space.
Integrability is proved independently of the numerical value of the integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {G : Fin n → Ω → ℝ} {A : Fin n → Fin m → ℝ}

theorem bridge18_center (hl : Bridge18Law μ G A) : Centered μ G := by
  intro i
  refine (bridge18_transfer hl (measurable_pi_apply i)).trans ?_
  cases m with
  | zero => simp [gibbs18Lin]
  | succ m =>
    have hi (j : Fin (m+1)) (_ : j ∈ Finset.univ) :
        Integrable (fun z => A i j*z j) (gaussianSpace (m+1)) :=
      ((canonical_scores _).1 j).const_mul _
    unfold gibbs18Lin
    rw [integral_finset_sum _ hi]
    exact Finset.sum_eq_zero (fun j _ => by
      rw [integral_mul_left,(canonical_scores (m+1)).2.1 j,mul_zero])

theorem bridge18_moment (hl : Bridge18Law μ G A) (i j : Fin n) :
    Integrable (fun z => (G i z-G j z)^2) μ ∧
      (∫ z, (G i z-G j z)^2 ∂μ) = gibbs18Inc A i j := by
  have hm : Measurable (fun x : Fin n → ℝ => (x i-x j)^2) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)).pow_const 2
  have h := bridge18_sum (fun k => A i k - A j k)
  have he (z : Fin m → ℝ) :
      gibbs18Lin A z i - gibbs18Lin A z j = ∑ k, (A i k - A j k)*z k := by
    simp only [gibbs18Lin,sub_mul,Finset.sum_sub_distrib]
  refine ⟨(bridge18_integrable hl hm).mpr ?_, (bridge18_transfer hl hm).trans ?_⟩
  · simpa only [he] using h.1
  · simpa only [he,gibbs18Inc] using h.2

end Selection
