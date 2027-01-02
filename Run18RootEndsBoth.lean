import Run18RootEndsLeft
import Run18RootEndsRight
import Run18RootConstResult

/-! Each infinite row equates two endpoint values in adjacent multiplicity patterns to its own midpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootends18_both [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) :
    orbit11Track k 0 (l+m) α h (1/2) = orbit11Track (k+l) 0 m α h (1/2) ∧
    orbit11Track k 0 (l+m) α h (1/2) =
      gaussianWidth (B.ray (1/2) (orbit11Radius k l m α h (1/2))) := by
  have he := rootconst18_result B ha hk hl hm hi
  obtain ⟨d,hd,hd'⟩ := he 0 (by norm_num)
  obtain ⟨e,he,he'⟩ := he 1 (by norm_num)
  have hx := (rootends18_left B ha hk hm hd).trans hd'
  have hy := (rootends18_right B ha hk hm he).trans he'
  exact ⟨hy.trans hx.symm,hy⟩

theorem rootends18_eq (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) :
    orbit11Track k 0 (l+m) α h (1/2) = orbit11Track (k+l) 0 m α h (1/2) := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  exact (rootends18_both (Orbit11Block.canon (le_refl (k+l+m))) ha hk hl hm hi).1

end Selection
