import Run18TurnSign
import Run18TurnCompare

/-! Smooth comparison allowing different latent dimensions
and arbitrary deterministic row offsets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m r n : ℕ} [NeZero n] {A : Fin n → Fin m → ℝ} {B : Fin n → Fin r → ℝ}

theorem turn18_smooth (hd : ∀ i j, gibbs18Inc A i j ≤ gibbs18Inc B i j) (d : Fin n → ℝ) :
    (∫ x, gibbs18F (fun i => gibbs18Lin A x i + d i) ∂gaussianSpace m) ≤
      ∫ y, gibbs18F (fun i => gibbs18Lin B y i + d i) ∂gaussianSpace r := by
  have h := turn18_compare (turn18_left r A) (turn18_right m B) d
    (fun _ ht => turn18_sign hd d ht)
  let f := fun x => gibbs18F (fun i => gibbs18Lin A x i + d i)
  let g := fun y => gibbs18F (fun i => gibbs18Lin B y i + d i)
  change (∫ z, f z.1 ∂(gaussianSpace m).prod (gaussianSpace r)) ≤
    ∫ z, g z.2 ∂(gaussianSpace m).prod (gaussianSpace r) at h
  rw [integral_fun_fst f,integral_fun_snd g] at h
  simpa [f,g] using h

end Selection
