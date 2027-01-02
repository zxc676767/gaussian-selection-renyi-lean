import Run18PhaseCellFtc

/-! The radial correction fixes each zero and all points with vanishing derivative. Its derivative vanishes at every simple zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {E B : ℝ → ℝ} {a b x : ℝ}

def scalesign18B (E : ℝ → ℝ) (t : ℝ) :=
  t - E t * deriv E t / (E t ^ 2 + deriv E t ^ 2)

theorem scalesign18_fixed (h : E x = 0 ∨ deriv E x = 0) : scalesign18B E x = x := by
  rcases h with h|h <;> simp [scalesign18B,h]

theorem scalesign18_smooth (he : ContDiffAt ℝ 1 E x)
    (hd : ContDiffAt ℝ 1 (deriv E) x) (hn : E x = 0 → deriv E x ≠ 0) :
    ContDiffAt ℝ 1 (scalesign18B E) x := by
  have hp : 0 < E x ^ 2 + deriv E x ^ 2 := by
    by_cases hx : E x = 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hn hx))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  exact contDiffAt_id.sub ((he.mul hd).div ((he.pow 2).add (hd.pow 2)) hp.ne')

theorem scalesign18_flat (he : DifferentiableAt ℝ E x)
    (hd : DifferentiableAt ℝ (deriv E) x) (hz : E x = 0) (hn : deriv E x ≠ 0) :
    HasDerivAt (scalesign18B E) 0 x := by
  have hp : E x ^ 2 + deriv E x ^ 2 ≠ 0 := by simp [hz,hn]
  have h := he.hasDerivAt
  have h' := hd.hasDerivAt
  have hl := (hasDerivAt_id' x).sub
    ((h.mul h').div ((h.pow 2).add (h'.pow 2)) hp)
  convert hl using 1
  rw [hz]
  field_simp
  ring

end Selection
