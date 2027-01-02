import Run18ScaleOriginCancel
import Run18ScaleSmoothProb

/-! Every admissible three-block profile is stationary at radius zero, including a zero middle multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem scaleorigin18_result (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (l : ℕ) (u : ℝ) :
    deriv (orbit11Power k l m α u) 0 = 0 := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B : Orbit11Block (k+l+m) k l m := Orbit11Block.canon (le_refl _)
  have he : (fun x => k * orbit11A k l m u x + l * orbit11B k l m u x +
      m * orbit11C k l m u x) = fun _ => (1:ℝ) := funext (B.upper17_total hk u)
  have hp : DifferentiableAt ℝ (orbit11A k l m u) 0 := by
    rw [scalesmooth18_a hk]
    exact (scalemix18_analytic _ _ _ _ _ _ _).differentiableAt
  have hr : DifferentiableAt ℝ (orbit11C k l m u) 0 := by
    rw [scalesmooth18_c hm]
    exact (scalemix18_analytic _ _ _ _ _ _ _).differentiableAt
  have h₂ : orbit11C k l m u 0 = orbit11A k l m u 0 := by simp [orbit11A,orbit11C]
  by_cases hl : 0 < l
  · have hq : DifferentiableAt ℝ (orbit11B k l m u) 0 := by
      rw [scalesmooth18_b hl]
      exact (scalemix18_analytic _ _ _ _ _ _ _).differentiableAt
    exact scaleorigin18_cancel ha hp hq hr he (by simp [orbit11B,orbit11A]) h₂
  have e : l = 0 := by omega
  subst l
  have he' : (fun x => k * orbit11A k 0 m u x + 0 * orbit11A k 0 m u x +
      m * orbit11C k 0 m u x) = fun _ => (1:ℝ) := by simpa using he
  unfold orbit11Power
  simpa using scaleorigin18_cancel ha hp hp hr he' rfl h₂

end Selection
