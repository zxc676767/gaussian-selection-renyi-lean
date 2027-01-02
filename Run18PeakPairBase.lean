import Run18PeakCutResult

/-! A closed condition that retains two distinct coordinates above a prescribed scale in a compactness argument. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def peakpair18Two (p : Fin (n+1) → ℝ) (u : ℝ) : Prop :=
  ∃ i j, j ≠ i ∧ centerlaw18R u ≤ p i ∧ centerlaw18R u ≤ p j

theorem peakpair18_closed (n : ℕ) (u : ℝ) :
    IsClosed {p : Fin (n+1) → ℝ | peakpair18Two p u} := by
  simp only [peakpair18Two,setOf_exists]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  by_cases h : j = i
  · simp [h]
  simp only [h,ne_eq,not_false_eq_true,true_and]
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const (continuous_apply j))

end Selection
