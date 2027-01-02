import Orbit11Convex

/-! Moving positive mass from the second coordinate to the first strictly increases the power sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_transfer (ha : 1 < α) {a b A B : ℝ}
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hba : b ≤ a)
    (hu : a < A) (he : a+b = A+B) :
    a^α + b^α < A^α + B^α := by
  have hx := orbit11_above ha hb hba hu
  have hy := orbit11_tangent ha hb hB
  have hz := congrArg (fun t => α * b^(α-1)*t) he
  dsimp only at hz
  linarith only [hx,hy,hz]

def threelevel18P (α x z : ℝ) := x^α + (1-x-z)^α + z^α

theorem threelevel18_cont (ha : 1 < α) (x : ℝ) :
    Continuous (threelevel18P α x) := by
  have hc := Real.continuous_rpow_const (show 0 ≤ α from zero_le_one.trans ha.le)
  exact (continuous_const.add (hc.comp (continuous_const.sub continuous_id))).add hc

end Selection
