import Run18PhaseCapStop
import Orbit11Direct

/-! Recover a nonnegative integer from a bounded superlevel test, including the zero case. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

theorem phasecap18_encode {P : ℝ → Prop}
    (he : ∀ t ∈ Ioo (0:ℝ) 1, P t ↔ orbit11Lift t < (n : ℝ)) :
    orbit11Lift (orbit11Length P) = (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · have hu : ∀ t ∈ Ioo (0:ℝ) 1, ¬ P t := by
      intro t ht
      rw [he t ht,Nat.cast_zero]
      exact not_lt.mpr (div_pos ht.1 (sub_pos.mpr ht.2)).le
    rw [phasecap18_empty hu]
    simp [orbit11Lift]
  have hp : 0 < (n : ℝ) := by exact_mod_cast h
  rw [orbit11_length_cut (orbit11_unit hp) (fun t ht => (he t ht).trans
    (orbit11_lift_lt ht hp)),orbit11_lift hp]

end Selection
