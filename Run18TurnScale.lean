import Run18TurnInt
import Run18GibbsLinear
import Run18GibbsEnergy

/-! Simultaneous scaling of the matrix, offsets and exact maximum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m n : ℕ}

def turn18Scale (k : ℝ) (A : Fin n → Fin m → ℝ) (i : Fin n) (l : Fin m) := k*A i l

theorem turn18_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (i j : Fin n) :
    gibbs18Inc (turn18Scale k A) i j = k^2 * gibbs18Inc A i j := by
  unfold gibbs18Inc turn18Scale
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem turn18_linear (k : ℝ) (A : Fin n → Fin m → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    gibbs18Lin (turn18Scale k A) z i = k*gibbs18Lin A z i := by
  unfold gibbs18Lin turn18Scale
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

variable [NeZero n]

theorem turn18_top {k : ℝ} (hk : 0 ≤ k) (x : Fin n → ℝ) :
    topValue (fun i => k*x i) = k*topValue x := by
  obtain ⟨i,hi⟩ := topValue_attained x
  refine le_antisymm (topValue_le (fun j => mul_le_mul_of_nonneg_left (le_topValue x j) hk)) ?_
  rw [← hi]
  exact le_topValue (fun j => k*x j) i

theorem turn18_scaled_window {k : ℝ} (hk : 0 ≤ k) (A : Fin n → Fin m → ℝ)
    (d : Fin n → ℝ) (z : Fin m → ℝ) :
    let x := fun i => gibbs18Lin A z i + d i
    let y := fun i => gibbs18Lin (turn18Scale k A) z i + k*d i
    k*topValue x ≤ gibbs18F y ∧ gibbs18F y ≤ k*topValue x + log n := by
  intro x y
  have he : y = fun i => k*x i := by
    funext i
    simp only [x,y,turn18_linear,mul_add]
  rw [he,← turn18_top hk x]
  exact gibbs18_window _

end Selection
