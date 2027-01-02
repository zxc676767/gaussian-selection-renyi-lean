import Run18ScaleCompactResult
import Mathlib.Analysis.Calculus.MeanValue

/-! The lifted profile has the same slope at zero and inherits strict radial growth. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scalecompact18_at (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L))
    (ht : t < 1) :
    deriv (scalecompact18E p L) t = deriv p (orbit11Lift t) * (1+orbit11Lift t)^2 := by
  rw [(scalecompact18_first hp hl).2]
  exact if_pos ht

theorem scalecompact18_zero (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L)) :
    deriv (scalecompact18E p L) 0 = deriv p 0 := by
  rw [scalecompact18_at hp hl zero_lt_one]
  simp [orbit11Lift]

theorem scalecompact18_pos (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L))
    (hd : ∀ x > 0, 0 < deriv p x) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (scalecompact18E p L) t := by
  have ht' : 0 < orbit11Lift t := div_pos ht.1 (sub_pos.mpr ht.2)
  rw [scalecompact18_at hp hl ht.2]
  exact mul_pos (hd _ ht') (by positivity)

theorem scalecompact18_mono (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L))
    (hd : ∀ x > 0, 0 < deriv p x) :
    StrictMonoOn (scalecompact18E p L) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (scalecompact18_first hp hl).1.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ ht => scalecompact18_pos hp hl hd ht

end Selection
