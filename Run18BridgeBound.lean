import Run18BridgeMoment
import Run18BridgeSurplus

/-! Prescribed selection probabilities, including zero components. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Fin n → Ω → ℝ}
  {A : Fin n → Fin m → ℝ} {D : ℝ} {I : Ω → Fin n}

def Bridge18Diameter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (G : Fin n → Ω → ℝ) (D : ℝ) : Prop :=
  ∀ i j, (∫ z, (G i z-G j z)^2 ∂μ) ≤ D^2

omit [NeZero n] [IsProbabilityMeasure μ] in
theorem bridge18_diameter (hl : Bridge18Law μ G A) :
    Bridge18Diameter μ G D ↔ ∀ i j, gibbs18Inc A i j ≤ D^2 := by
  unfold Bridge18Diameter
  simp_rw [fun i j => (bridge18_moment hl i j).2]

theorem bridge18_bound (hd : 0 < D) (hl : Bridge18Law μ G A)
    (he : Bridge18Diameter μ G D) (hi : Measurable I) :
    reward μ G I ≤ bridge18Scale D * gaussianWidth (pickMass μ I) := by
  have hs := bridge18_pos hd
  rw [mul_comm, ← div_le_iff₀ hs]
  unfold gaussianWidth width
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨c, rfl⟩
  rw [div_le_iff₀ hs, mul_comm]
  let s := bridge18Scale D
  have hu := selectionBound (bridge18_int hl) hi (fun i => s*c i)
  have hv := bridge18_prices hd hl ((bridge18_diameter hl).mp he) c
  change reward μ G I ≤ s * (surplus (gaussianSpace n) (fun i z => z i) c -
    ∑ i, pickMass μ I i * c i)
  rw [mul_sub,Finset.mul_sum]
  refine hu.trans (sub_le_sub hv ?_)
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => mul_left_comm s _ _))

end Selection
