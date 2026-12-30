import NoTies
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

/-! Gaussian score laws satisfy the analytic hypotheses of the finite selection problem. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {n : ℕ}

theorem gaussianAtomless (m : ℝ) (hv : v ≠ 0) :
    NoAtoms (gaussianReal m v) :=
  ⟨fun x => gaussianReal_absolutelyContinuous m hv (measure_singleton x)⟩

theorem gaussianExpInterior (hX : μ.map X = gaussianReal m v) :
    0 ∈ interior (integrableExpSet X μ) := by
  have hall : integrableExpSet X μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun ω => Real.exp (t * X ω)) μ
    by_contra hn
    exact (Real.exp_pos _).ne' ((mgf_gaussianReal hX t).symm.trans (mgf_undef hn))
  rw [hall, interior_univ]
  exact Set.mem_univ _

theorem gaussianIntegrable (hX : μ.map X = gaussianReal m v) :
    Integrable X μ := by
  simpa using integrable_pow_of_mem_interior_integrableExpSet (gaussianExpInterior hX) 1

/-- The expectation of each Gaussian score equals its location parameter. -/
theorem gaussianMean (hX : μ.map X = gaussianReal m v) :
    (∫ ω, X ω ∂μ) = m := by
  have h := hasDerivAt_id' (0 : ℝ)
  have hd := ((h.const_mul m).add (((h.pow 2).const_mul (v : ℝ)).div_const 2)).exp
  rw [← deriv_mgf_zero (gaussianExpInterior hX), funext (mgf_gaussianReal hX)]
  simpa using hd.deriv

theorem gaussianTieFree [IsFiniteMeasure μ] {Z : Fin n → Ω → ℝ}
    {M : Fin n → ℝ} {V : Fin n → ℝ≥0}
    (hZ : ∀ i, μ.map (Z i) = gaussianReal (M i) (V i)) (hv : ∀ i, V i ≠ 0)
    (hind : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ) : TieFree μ Z := by
  refine tieFree_of_pairwise (fun i => (gaussianIntegrable (hZ i)).aemeasurable) ?_ hind
  intro i
  rw [hZ i]
  exact gaussianAtomless _ (hv i)

theorem standardGaussianScores [IsFiniteMeasure μ] {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, μ.map (Z i) = gaussianReal 0 1)
    (hind : iIndepFun (fun _ => inferInstance) Z μ) :
    (∀ i, Integrable (Z i) μ) ∧ (∀ i, (∫ ω, Z i ω ∂μ) = 0) ∧ TieFree μ Z :=
  ⟨fun i => gaussianIntegrable (hZ i), fun i => gaussianMean (hZ i),
    gaussianTieFree (M := fun _ => 0) (V := fun _ => 1) hZ (fun _ => one_ne_zero)
      (fun _ _ hij => hind.indepFun hij)⟩

end Selection

