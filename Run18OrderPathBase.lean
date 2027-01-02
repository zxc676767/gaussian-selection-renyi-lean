import Run18CenterLawInvert
import Run18TailMassLeader

/-! The normalized mass at the varying entropy of a fixed law is a continuous ratio on positive intervals where the denominator is positive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def ordpath18M (p : Fin n → ℝ) (u : ℝ) :=
  (1-∑ i, (p i)^(1+u))/(centerlaw18D u*centerlaw18R u)

theorem ordpath18_eq (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h) :
    ordpath18M p u = centerlaw18M u h := by
  rw [ordpath18M,tailmass18_power hp hu he,centerlaw18M]

theorem ordpath18_radius (hu : 0 < u) : ContinuousAt centerlaw18R u := by
  have hz := centerlaw18_z
  have hd : 2*horizon18Z - 1 ≠ 0 := by linarith only [horizon18_root.1]
  unfold centerlaw18R centerlaw18K
  fun_prop (disch := positivity)

theorem ordpath18_den (hu : 0 < u) : ContinuousAt centerlaw18D u := by
  have hr := (ordpath18_radius hu).rpow continuousAt_id (Or.inl (centerlaw18_radius _).ne')
  exact (continuousAt_const.add continuousAt_id).sub hr

end Selection
