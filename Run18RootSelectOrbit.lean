import Run18RootSelectFilter
import Orbit11Winners

/-! The winning indices describe the full set of optimal laws up to permutation, including entropy endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ}

theorem rootselect18_orbit [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    Orbit11Opt upper α h p ↔ ∃ I ∈ rootselect18Index upper n α h,
      ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  cases upper
  · rw [Orbit11Opt,if_neg (by decide),Orbit11Index.min_orbit_iff ha hh]
    simp only [rootselect18_min ha,and_assoc]
  rw [Orbit11Opt,if_pos rfl,Orbit11Index.max_orbit_iff ha hh]
  simp only [rootselect18_max ha,and_assoc]

end Selection
