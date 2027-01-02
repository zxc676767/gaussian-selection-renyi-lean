import Run18ScaleMixResult
import Orbit11Profile

/-! Identification of each participating probability as a one-dimensional Gaussian mixture. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

theorem scalesmooth18_a (hk : 0 < k) (l m : ℕ) (u : ℝ) :
    orbit11A k l m u = scalemix18P (k-1) l m 0 u 1 := by
  funext d
  simpa only [upper17Moment,pow_zero,mul_one,orbit11A,orbit11J,scalemix18P,zero_mul,one_mul]
    using upper17_formulaA hk l m 0 u d

theorem scalesmooth18_b (hl : 0 < l) (k m : ℕ) (u : ℝ) :
    orbit11B k l m u = scalemix18P k (l-1) m (-u) 0 (1-u) := by
  funext d
  simpa only [upper17Moment,pow_zero,mul_one,orbit11B,orbit11J,scalemix18P,zero_mul,
    one_mul,neg_mul,sub_mul] using upper17_formulaB hl k m 0 u d

theorem scalesmooth18_c (hm : 0 < m) (k l : ℕ) (u : ℝ) :
    orbit11C k l m u = scalemix18P k l (m-1) (-1) (u-1) 0 := by
  funext d
  simpa only [upper17Moment,pow_zero,mul_one,orbit11C,orbit11J,scalemix18P,zero_mul,
    one_mul,neg_mul,sub_mul] using upper17_formulaC hm k l 0 u d

end Selection
