import Run18GibbsLinear

/-! Gaussian vectors specified by equality in distribution to a
linear image of a finite product of independent standard normals.
The ambient sample space may carry further randomization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

structure Bridge18Law (μ : Measure Ω) (G : Fin n → Ω → ℝ) (A : Fin n → Fin m → ℝ) : Prop where
  measurable : Measurable (fun z i => G i z)
  law : μ.map (fun z i => G i z) = (gaussianSpace m).map (gibbs18Lin A)

variable {μ : Measure Ω} {G : Fin n → Ω → ℝ} {A : Fin n → Fin m → ℝ}

theorem bridge18_meas (A : Fin n → Fin m → ℝ) : Measurable (gibbs18Lin A) :=
  (continuous_pi (fun i => gibbs18_lin A i)).measurable

theorem bridge18_model (A : Fin n → Fin m → ℝ) :
    Bridge18Law (gaussianSpace m) (fun i z => gibbs18Lin A z i) A :=
  ⟨bridge18_meas A, rfl⟩

theorem bridge18_transfer (hl : Bridge18Law μ G A) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    (∫ z, f (fun i => G i z) ∂μ) = ∫ z, f (gibbs18Lin A z) ∂gaussianSpace m := by
  rw [← integral_map hl.measurable.aemeasurable hf.aestronglyMeasurable,
    ← integral_map (bridge18_meas A).aemeasurable hf.aestronglyMeasurable, hl.law]

theorem bridge18_integrable (hl : Bridge18Law μ G A) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    Integrable (fun z => f (fun i => G i z)) μ ↔
      Integrable (fun z => f (gibbs18Lin A z)) (gaussianSpace m) := by
  have hu := integrable_map_measure (μ := μ) hf.aestronglyMeasurable hl.measurable.aemeasurable
  have hv := integrable_map_measure (μ := gaussianSpace m)
    hf.aestronglyMeasurable (bridge18_meas A).aemeasurable
  rw [hl.law] at hu
  exact hu.symm.trans hv

theorem bridge18_int (hl : Bridge18Law μ G A) (i : Fin n) : Integrable (G i) μ :=
  (bridge18_integrable hl (measurable_pi_apply i)).mpr (gibbs18_int A i)

end Selection
