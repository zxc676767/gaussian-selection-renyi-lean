import Run18RootMomentResult
import Orbit11Bijection

/-! Within a fixed row, no two listed angles can represent the same law even after independent permutations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

omit [NeZero n] in
theorem rootclass18_index (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hu : u ∈ rootdirect18Row k l m α h) :
    (Orbit11Index.mk k l m u hs.1).allowed upper α h := by
  rw [rootdirect18_result ha hs] at hu
  exact (rootlist18_result ha _).mpr ⟨hs,hu⟩

omit [NeZero n] in
theorem rootclass18_unique (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) {v : ℝ}
    (hu : u ∈ rootdirect18Row k l m α h) (hv : v ∈ rootdirect18Row k l m α h)
    (σ τ : Equiv.Perm (Fin n))
    (h₁ : p = orbit11Point α h u hs.1 ∘ σ)
    (h₂ : p = orbit11Point α h v hs.1 ∘ τ) :
    u = v := by
  have hI := rootclass18_index ha hs hu
  have hJ := rootclass18_index ha hs hv
  have eI := (Orbit11Index.track _ ha hI).1
  have eJ := (Orbit11Index.track _ ha hJ).1
  change orbit11Point α h u hs.1 = _ at eI
  change orbit11Point α h v hs.1 = _ at eJ
  rw [eI] at h₁
  rw [eJ] at h₂
  exact congrArg Orbit11Index.u (Orbit11Index.unique _ _ ha hI hJ σ τ h₁ h₂)

end Selection
