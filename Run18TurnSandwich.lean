import Run18TurnScale

/-! The approximation error for a shifted expected maximum
can be kept independent of the latent dimension. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} [NeZero n]

def turn18Value (A : Fin n → Fin m → ℝ) (d : Fin n → ℝ) :=
  surplus (gaussianSpace m) (fun i z => gibbs18Lin A z i) d

def turn18Smooth {m n : ℕ} (A : Fin n → Fin m → ℝ) (d : Fin n → ℝ) :=
  ∫ z, gibbs18F (fun i => gibbs18Lin A z i + d i) ∂gaussianSpace m

theorem turn18_sandwich {k : ℝ} (hk : 0 ≤ k) (A : Fin n → Fin m → ℝ) (d : Fin n → ℝ) :
    k*turn18Value A d ≤ turn18Smooth (turn18Scale k A) (fun i => k*d i) ∧
      turn18Smooth (turn18Scale k A) (fun i => k*d i) ≤ k*turn18Value A d + log n := by
  have hi := (topIntegrable (gibbs18_int A) d).const_mul k
  have hj := turn18_int (X := fun z i => gibbs18Lin (turn18Scale k A) z i + k*d i)
    (μ := gaussianSpace m) (fun i => (gibbs18_int _ i).add (integrable_const _))
  unfold turn18Value turn18Smooth surplus
  rw [← integral_mul_left]
  refine ⟨integral_mono hi hj (fun z => (turn18_scaled_window hk A d z).1),?_⟩
  have hc := integrable_const (μ := gaussianSpace m) (log n)
  have hh := integral_mono hj (hi.add hc) (fun z => (turn18_scaled_window hk A d z).2)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hc] at hh
  simpa using hh

end Selection
