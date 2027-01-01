import Run18TurnUnder

/-! From a nonnegative mean derivative along the circular
path to comparison of the two endpoint integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → Fin n → ℝ}

theorem turn18_compare (ha : ∀ i, Integrable (fun z => A z i) μ)
    (hb : ∀ i, Integrable (fun z => B z i) μ) (d : Fin n → ℝ)
    (hp : ∀ t ∈ Ioo 0 (π/2), 0 ≤ ∫ z, turn18Grad A B d t z ∂μ) :
    (∫ z, gibbs18F (fun i => A z i + d i) ∂μ) ≤
      ∫ z, gibbs18F (fun i => B z i + d i) ∂μ := by
  let f (t : ℝ) := ∫ z, gibbs18F (turn18Path A B d t z) ∂μ
  have hd := turn18_under ha hb d
  have hm : MonotoneOn f (Icc 0 (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    exact (hp t ht).trans_eq (hd t).deriv.symm
  have hz : (0:ℝ) ≤ π/2 := by positivity
  have hl (z : Ω) : turn18Path A B d 0 z = fun i => A z i + d i := by
    funext i
    simp [turn18Path]
  have hu (z : Ω) : turn18Path A B d (π/2) z = fun i => B z i + d i := by
    funext i
    simp [turn18Path]
  simpa only [f,hl,hu] using hm (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz

end Selection
