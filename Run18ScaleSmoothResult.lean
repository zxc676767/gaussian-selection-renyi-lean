import Run18ScaleSmoothProb
import Run18ScaleSmoothLinear

/-! Full analytic radial power profile and sixth-order derivative decay, also for empty middle blocks. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

theorem scalesmooth18_middle (ha : 1 < α) (k l m : ℕ) (u : ℝ) :
    ScaleSmooth18 (fun d => (l:ℝ) * orbit11B k l m u d ^ α) := by
  by_cases hl : 0 < l
  · rw [scalesmooth18_b hl]
    exact scalesmooth18_mul _ (scalemix18_result ha _ _ _ _ _ _)
  have e : l = 0 := by omega
  subst l
  simpa only [Nat.cast_zero,zero_mul] using scalesmooth18_const 0

theorem scalesmooth18_result (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (l : ℕ) (u : ℝ) :
    ScaleSmooth18 (orbit11Power k l m α u) := by
  unfold orbit11Power
  rw [scalesmooth18_a hk,scalesmooth18_c hm]
  exact scalesmooth18_add (scalesmooth18_add
    (scalesmooth18_mul _ (scalemix18_result ha _ _ _ _ _ _)) (scalesmooth18_middle ha k l m u))
    (scalesmooth18_mul _ (scalemix18_result ha _ _ _ _ _ _))

end Selection
