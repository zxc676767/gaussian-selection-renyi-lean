import Run18SignRowsCount
import Run18SignRowsAngles
import Run18RootClassResult

/-! The sign formula counts winning angles and detects exactly the multiplicity patterns of optimal laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable [NeZero n]

theorem signrows18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    signrows18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [signrows18_count,signrows18_angles ha hh hs]

theorem signrows18_trace (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    signrows18Count upper n k l m α h = rootmoment18Wins upper n k l m α h := by
  rw [signrows18_result ha hh hs,rootmoment18_result ha hs]

theorem signrows18_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    0 < signrows18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  rw [signrows18_result ha hh hs,Nat.cast_pos,Finset.card_pos]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,rootclass18_back ha hs hu (Equiv.refl _) rfl⟩
  rintro ⟨p,hp⟩
  obtain ⟨u,⟨hu,_⟩,_⟩ := (rootclass18_result ha hh hs).mp hp
  exact ⟨u,hu⟩

end Selection
