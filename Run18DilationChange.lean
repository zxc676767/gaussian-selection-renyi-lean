import Run18DilationShift
import Run18DilationIntegrate

/-! A finite comparison between two arbitrary integer multiplicities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_change (hm : 0 < m) (hl : m < l)
    (hd : 0 ≤ d) (he : (l:ℝ)*exp (-(x*d)) = m)
    (hi : Integrable (dilation18Area m x))
    (hj : Integrable (dilation18Area l (x+2*d))) :
    (∫ t, dilation18Area l (x+2*d) t) ≤ ∫ t, dilation18Area m x t := by
  apply dilation18_integrate hm hl hi hj
  have h1 := dilation18_term hm hl.le hm x hi
  have h2 := dilation18_term hm hl.le (hm.trans hl) x hj
  have hu := integral_mono (h2.comp_add_right (-d)) (h1.const_mul (exp (-(x*d))))
    (dilation18_shift hm hl.le hd x)
  rw [integral_add_right_eq_self,integral_mul_left] at hu
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg l)).trans_eq (by rw [← mul_assoc,he])

end Selection
