import Run18RootEndsBoth
import Run18RootRowsResult

/-! A singleton can be moved across both mergers. Infinitely many stationary roots would equate the one-large and one-small laws and the genuine three-level midpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootends18_result [NeZero n] (B : Orbit11Block n 1 l m)
    (ha : 1 < α) (hl : 0 < l) (hm : 0 < m) (hi : rootrows18Many 1 l m α h) :
    orbit11Track 1 0 (l+m) α h (1/2) = orbit11Track (l+m) 0 1 α h (1/2) ∧
    orbit11Track 1 0 (l+m) α h (1/2) =
      gaussianWidth (B.ray (1/2) (orbit11Radius 1 l m α h (1/2))) := by
  obtain ⟨he,hv⟩ := rootends18_both B ha Nat.one_pos hl hm hi
  obtain ⟨hi',_,hi'',_,_⟩ := rootrows18_many ha Nat.one_pos hl hm hi
  have hf := rootends18_eq ha hl Nat.one_pos hm hi'
  have hg := rootends18_eq ha hl hm Nat.one_pos hi''
  rw [Nat.add_comm 1 l] at he
  rw [Nat.add_comm 1 m] at hf
  exact ⟨(he.trans hf.symm).trans hg,hv⟩

end Selection
