import RenyiLaw
import Run18BandTestHead

/-! Vary the tail mass while keeping the conditional tail law fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

def recovertail18P (q : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (1-x) (fun k : Fin n => x*q k)

theorem recovertail18_zero (q : Fin n → ℝ) (x : ℝ) : recovertail18P q x 0 = 1-x := by
  simp [recovertail18P]

theorem recovertail18_succ (q : Fin n → ℝ) (x : ℝ) (k : Fin n) :
    recovertail18P q x k.succ = x*q k := by
  simp [recovertail18P]

theorem recovertail18_law (hq : Law q) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    Law (recovertail18P q x) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [recovertail18_zero]
      linarith only [hx.2]
    | succ k =>
      rw [recovertail18_succ]
      exact mul_nonneg hx.1 (hq.1 k)
  rw [Fin.sum_univ_succ,recovertail18_zero]
  simp only [recovertail18_succ,← Finset.mul_sum,hq.2,mul_one,sub_add_cancel]

theorem recovertail18_leader (hq : Law q) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    ∀ i, recovertail18P q x i ≤ recovertail18P q x 0 := by
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ k =>
    rw [recovertail18_zero,recovertail18_succ]
    exact (mul_le_of_le_one_right hx.1 (law_le_one hq k)).trans (by linarith only [hx.2])

end Selection
