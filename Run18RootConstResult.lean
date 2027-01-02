import Run18RootConstMiddle
import Run18RootConstEnd

/-! If a row has infinitely many roots, every positive solution of its radial equation on the closed angular interval has the same width. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootconst18_result [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) :
    ∀ t ∈ Icc (0:ℝ) 1, ∃ d, Orbit11Scale k l m α h t d ∧
      gaussianWidth (B.ray t d) =
        gaussianWidth (B.ray (1/2) (orbit11Radius k l m α h (1/2))) := by
  intro t ht
  obtain ⟨d,hd⟩ := (rootconst18_series ha hk hl hm hi).2 t ht
  have hu : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  exact ⟨d,hd,rootconst18_end B ha hk hl hm (fun _ hs =>
    rootconst18_middle B ha hk hl hm hi hs hu) ht hd⟩

end Selection
